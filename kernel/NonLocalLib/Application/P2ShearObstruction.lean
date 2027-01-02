module

public import NonLocalLib.Application.P2ShearSlices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · What differentiating and integrating in time would require

The body obeys the local equation at all times. The initial values
below are actual values, not replacements by one-sided traces.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Slab

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Kernel.ConcentratingShear NonLocalLib.Kernel.UnitBox
open NonLocalLib.Application.P2.Body

theorem momentum_gap :
    (∫ x, loading 0 x ∂μ) = 0 ∧
    HasDerivAt (fun s => ∫ x, velocity s x ∂μ) ((2:ℝ) • axis) 0 ∧
    ¬ HasDerivAt (fun s => ∫ x, velocity s x ∂μ) (∫ x, loading 0 x ∂μ) 0 := by
  have hd : HasDerivAt (fun s => ∫ x, velocity s x ∂μ) ((2:ℝ) • axis) 0 := by
    simp_rw [total_velocity]
    exact meanSpeed_deriv.smul_const axis
  have h0 : (∫ x, loading 0 x ∂μ) = 0 := by simp [loading]
  refine ⟨h0,hd,fun h => ?_⟩
  have hn := congrArg norm (hd.unique h)
  norm_num [h0,norm_smul] at hn

theorem kinetic_int (t : ℝ) : Integrable (kinetic (fun _ => 1) velocity t) μ := by
  unfold kinetic
  simp only [one_mul]
  exact (square_velocity t).norm.integrable_sq.div_const 2

theorem density_deriv (t : ℝ) {x : Vec3} (hx : x ∈ cube) :
    HasDerivAt (fun s => kinetic (fun _ => 1) velocity s x)
      ⟪velocity t x,loading t x⟫ t := by
  convert ((trajectories t hx).2.norm_sq.div_const 2) using 1
  · simp [kinetic]
  · ring

theorem work_gap {t : ℝ} (ht : 0 < t) :
    ke t - (∫ s in (0:ℝ)..t, output s) = 4/15 := by
  rw [total_kinetic ht.ne',total_work]
  ring

/-- Failure of absolute integrability on the cylinder is proved from
the actual energy deficit, without appealing to a formal divergence. -/
theorem no_fubini {t : ℝ} (ht : 0 < t) :
    ¬ Integrable (fun p : ℝ × Vec3 => ⟪velocity p.1 p.2,loading p.1 p.2⟫)
      ((volume.restrict (Ioc 0 t)).prod μ) := by
  intro hi
  have he : (∫ s in (0:ℝ)..t, output s) = ke t - ke 0 :=
    integrate_power (e := kinetic (fun _ => 1) velocity)
      (r := fun s x => ⟪velocity s x, loading s x⟫) ht.le (kinetic_int 0)
      (kinetic_int t) hi (cube_ae.mono fun _ hx s _ => density_deriv s hx)
  linarith [initial_kinetic, work_gap ht]

theorem trace :
    Tendsto ke (𝓝[>] (0:ℝ)) (𝓝 (4/15)) := by
  rw [← mass_initial]
  refine ((mass_deriv 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (total_kinetic (ne_of_gt ht)).symm

end NonLocalLib.Application.P2.Slab
