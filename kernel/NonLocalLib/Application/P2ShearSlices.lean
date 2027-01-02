module

public import NonLocalLib.Application.P2UnitShear
public import NonLocalLib.Kernel.ShearIntegrals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · Actual deformations, states and body integrals in the unit cube
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Slab

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Kernel.ConcentratingShear NonLocalLib.Kernel.UnitBox
open NonLocalLib.Application.P2.Body

theorem square_axis {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp (fun x : Vec3 => f (x 0) • axis) 2 μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hm := (project (0 : Fin 3)).integrable_comp_of_integrable
    ((hf.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self)
  refine MemLp.of_bound (hm.aestronglyMeasurable.smul aestronglyMeasurable_const) C ?_
  filter_upwards [cube_ae] with x hx
  simpa [norm_smul] using hC (x 0) (Ioc_subset_Icc_self (coord hx 0))

theorem square_position (t : ℝ) : MemLp (position t) 2 μ := by
  obtain ⟨C,hC⟩ := (isBounded_iff_subset_closedBall (0 : Vec3)).mp
    (show Bornology.IsBounded cube from bounded)
  have id2 : MemLp (fun x => x) 2 μ := by
    refine MemLp.of_bound continuous_id.aestronglyMeasurable C ?_
    filter_upwards [cube_ae] with x hx
    simpa using hC hx
  exact id2.add (square_axis (continuous_slices t).1)

theorem square_velocity (t : ℝ) : MemLp (velocity t) 2 μ :=
  square_axis (continuous_slices t).2.1

theorem square_loading (t : ℝ) : MemLp (loading t) 2 μ :=
  square_axis (continuous_slices t).2.2

def Y (t : ℝ) (x : Vec3) : Field μ :=
  bond ((square_position t).toLp _) (position t x)

theorem state (t : ℝ) (x : Vec3) :
    ⇑(Y t x) =ᵐ[μ] fun y => position t y - position t x := by
  filter_upwards [bond_ae ((square_position t).toLp _) (position t x),
    (square_position t).coeFn_toLp] with y he hy
  rw [Y,he,hy]

theorem total_velocity (t : ℝ) :
    (∫ x, velocity t x ∂μ) = meanSpeed t • axis := by
  unfold velocity
  rw [integral_smul_const, ← integral_speed]
  exact congrArg (fun u : ℝ => u • axis) (integrate 0 (continuous_slices t).2.1)

def ke (t : ℝ) := ∫ x, kinetic (fun _ => 1) velocity t x ∂μ

theorem total_kinetic {t : ℝ} (ht : t ≠ 0) : ke t = mass t := by
  rw [ke,← integral_energy ht,← integrate (0 : Fin 3) (continuous_quadratic t).1]
  apply integral_congr_ae
  filter_upwards with x
  simp [kinetic,velocity,NonLocalLib.Kernel.ConcentratingShear.energy,norm_smul]

def output (t : ℝ) := ∫ x, ⟪velocity t x,loading t x⟫ ∂μ

theorem total_output (t : ℝ) : output t = rate t := by
  rw [output,← integral_power,← integrate (0 : Fin 3) (continuous_quadratic t).2]
  apply integral_congr_ae
  filter_upwards with x
  simp [velocity,loading,NonLocalLib.Kernel.ConcentratingShear.power,real_inner_smul_left,
    real_inner_smul_right,mul_comm]

theorem total_work (t : ℝ) : (∫ s in (0:ℝ)..t, output s) = mass t - 4/15 := by
  rw [show output = rate from funext total_output, work]

theorem initial_kinetic : ke 0 = 0 := by simp [ke,kinetic,velocity]

end NonLocalLib.Application.P2.Slab
