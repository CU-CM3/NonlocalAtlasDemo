module
public import NonLocalLib.Kernel.CylinderProbe
public import NonLocalLib.Kernel.ProbeReadings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A differentiable axial probe testing the transverse part of the deformation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {g : Screen e → ℝ} {a b c s t M : ℝ} {y z : Screen e}

open NonLocalLib.Kernel.SliceLimit (Test)

theorem hat_deriv_bound : ∃ H : ℝ, 0 ≤ H ∧ ∀ s, |deriv hat s| ≤ H := by
  obtain ⟨H,hH⟩ := (show HasCompactSupport hat from
    (bubble ℝ zero_lt_one).hasCompactSupport).deriv.exists_bound_of_continuous
      (hat_smooth.continuous_deriv le_rfl)
  exact ⟨H,(norm_nonneg _).trans (hH 0),fun t => by rw [← Real.norm_eq_abs]; exact hH t⟩

def slopeTest (hr : 0 < r) (h : closedBall c r ⊆ Ioo a b) : Test (Icc a b) where
  φ := deriv (probe c r)
  d := deriv (deriv (probe c r))
  deriv t := by
    have hc : ContDiff ℝ (1 + 1) (probe c r) :=
      (show ContDiff ℝ (1 + 1) hat from (bubble ℝ zero_lt_one).contDiff).comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact ((hc.deriv' (n:=1)).differentiable one_ne_zero t).hasDerivAt
  continuous := by
    have hc : ContDiff ℝ (1 + 1) (probe c r) :=
      (show ContDiff ℝ (1 + 1) hat from (bubble ℝ zero_lt_one).contDiff).comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact (hc.deriv' (n:=1)).continuous_deriv le_rfl
  compact := (probe_compact c hr).deriv
  inside := (tsupport_deriv_subset).trans ((probe_support c hr).trans (h.trans Ioo_subset_Icc_self))

theorem slope_bound {H : ℝ} (h : ∀ t, |deriv hat t| ≤ H) (c t : ℝ) (hr : 0 < r) :
    |deriv (probe c r) t| ≤ H / r := by
  rw [probe_deriv,abs_mul,abs_inv,abs_of_pos hr,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

def response (e : E) (v : E → ℝ) (c r : ℝ) (z : Screen e) :=
  ∫ t, readLine e v z t * deriv (probe c r) t

theorem response_integrable {v : E → ℝ} (he : ‖e‖ = 1) (hi : Integrable v volume)
    (c : ℝ) (hr : 0 < r) : Integrable (response e v c r) volume := by
  obtain ⟨H,_,hH⟩ := hat_deriv_bound
  have hf := split_integrable he hi
  have hp : AEStronglyMeasurable (fun p : ℝ × Screen e => deriv (probe c r) p.1)
      (volume.prod volume) :=
    (((probe_smooth c r).continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable
  exact (hf.mul_bdd hp (c:=H/r) (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]; exact slope_bound hH _ _ hr)).integral_prod_right

#print axioms hat_deriv_bound
#print axioms slope_bound
#print axioms response_integrable

end NonLocalLib.Kernel.Slicing
