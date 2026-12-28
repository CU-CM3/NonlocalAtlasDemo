module

public import NonLocalLib.Application.I6FifthReflect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive normalization and exact affine reproduction at a disk centre
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet.Disk
variable {U : Sheet d} (D : Disk U)

theorem lower : volume.real D.footRegion / 2 ≤ D.total := by
  have hi := (D.continuous_tent.comp U.foot_cont).continuousOn.integrableOn_compact
    (μ := volume) (U.tube_compact 1)
  have hf : volume D.footRegion < ∞ :=
    (measure_mono D.footprint_subset).trans_lt (U.tube_compact 1).measure_lt_top
  rw [D.total_eq]
  apply le_trans _ (setIntegral_mono_set hi
    (Eventually.of_forall fun x => D.nonneg (U.foot x)) (Eventually.of_forall D.footprint_subset))
  apply le_trans _ (integral_mono_ae
    (integrableOn_const (C := (1/2:ℝ)) hf.ne) (hi.mono_set D.footprint_subset) ?_)
  · rw [setIntegral_const,smul_eq_mul]
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem D.footprint_open.measurableSet] with x hx
  apply le_trans _ (le_max_left _ _)
  have hh : dist (U.foot x) D.z / D.r ≤ 1/2 := by
    rw [div_le_iff₀ D.pos]
    linarith only [hx.2]
  change 1/2 ≤ 1 - dist (U.foot x) D.z / D.r
  linarith

theorem total_pos : 0 < D.total := by
  have hp := D.footprint_open.measure_pos (μ := volume) ⟨D.mid,D.mid_mem⟩
  have hf : volume D.footRegion < ∞ :=
    (measure_mono D.footprint_subset).trans_lt (U.tube_compact 1).measure_lt_top
  exact (half_pos (ENNReal.toReal_pos hp.ne' hf.ne)).trans_le D.lower

def normalized (x : Plane d) := D.total⁻¹ * D.tent x

theorem normal_cont : Continuous D.normalized := continuous_const.mul D.continuous_tent

theorem normal_bound (x : Plane d) : |D.normalized x| ≤ D.total⁻¹ := by
  rw [normalized,abs_mul,abs_of_pos (inv_pos.mpr D.total_pos)]
  exact mul_le_of_le_one_right (inv_pos.mpr D.total_pos).le (D.bound _)

theorem face_integrable (U : Sheet d) {g : Plane d → ℝ} (hg : Continuous g) :
    Integrable g U.face := by
  have hi : IntegrableOn g U.patch U.face := hg.continuousOn.integrableOn_compact U.compact
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem U.face_ae] at hi

theorem exact_center (r : ℝ) (g : Plane d) :
    U.select D.normalized (planeField r g) = r + ⟪g,D.z⟫ := by
  have he (x : Plane d) : D.normalized x * (planeField r g).u x =
      D.total⁻¹ * ((r+⟪g,D.z⟫)*D.tent x + D.deviation g x) := by
    rw [normalized,deviation,inner_sub_right]
    change _ * (r+⟪g,x⟫) = _
    ring
  unfold select
  simp_rw [he]
  rw [integral_const_mul,integral_add ((face_integrable U D.continuous_tent).const_mul _)
    (face_integrable U (D.dev_cont g)),D.mean,add_zero,integral_const_mul]
  change D.total⁻¹ * ((r+⟪g,D.z⟫)* D.total) = _
  rw [mul_left_comm,inv_mul_cancel₀ D.total_pos.ne',mul_one]

def dual : U.Dual D.z where
  ψ := D.normalized
  cont := D.normal_cont
  support x hx hn := by rw [normalized,D.supported x hx hn,mul_zero]
  affine := D.exact_center

#print axioms dual

end Sheet.Disk

end NonLocalLib.Application.I6.Graded.Fifth
