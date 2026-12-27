module

public import NonLocalLib.Application.C7InteriorPaired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Integrability of the cutoff error against a singular kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}

variable {η : E → ℝ} {A : ℝ}


def moment (k : E → ℝ) (z : E) := k z * scale z^2

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Law.moment_nn (K : Law s b k) (z : E) : 0 ≤ moment k z :=
  mul_nonneg (K.nn z) (sq_nonneg _)

theorem Law.moment_int [Nontrivial E] (K : Law s b k) : Integrable (moment k) := by
  have hm := K.meas
  refine ⟨by unfold moment scale; fun_prop, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (f := ae volume) K.moment_nn)).mpr ?_⟩
  have h (z : E) : ENNReal.ofReal (moment k z) ≤ ENNReal.ofReal b *
      ENNReal.ofReal (NonLocalLib.Kernel.Fractional.weight (2*s) z * F8Radial.variation 1 ‖z‖) := by
    have hw : radial s z = NonLocalLib.Kernel.Fractional.weight (2*s) z := by
      unfold radial NonLocalLib.Kernel.Fractional.weight power
      rw [show -(Module.finrank ℝ E:ℝ)-2*s = -((Module.finrank ℝ E:ℝ)+2*s) by ring,
        Real.rpow_neg (norm_nonneg _),one_div]
    have hv : F8Radial.variation 1 ‖z‖ = scale z^2 := by
      by_cases h : ‖z‖ ≤ 1
      · simp [F8Radial.variation,h,scale]
      simp [F8Radial.variation,h,scale,min_eq_right (not_le.mp h).le]
    rw [← hw,hv,← ENNReal.ofReal_mul K.bound.le,← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (K.upper z) (sq_nonneg _))
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    F8Radial.integral_cost K.pos K.small zero_lt_one le_rfl]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem Cut.admits [Nontrivial E] (h : Cut η A) (K : Law s b k) (hu : Admits k u) :
    Admits k (h.mul u) := by
  have hi : Integrable (fun z => 2*A^2 * (cost k u z + moment k z * ‖u‖^2)) :=
    (Integrable.add hu (K.moment_int.mul_const _)).const_mul _
  refine hi.mono_nonneg (cost_meas K.meas _).aestronglyMeasurable
    (Eventually.of_forall (cost_nn K.nn _)) ?_
  filter_upwards with z
  have he : ‖bond z (h.mul u)‖ ≤ A * ‖bond z u‖ + A * scale z * ‖u‖ := by
    rw [bond_apply,bond_apply,h.mul_ax]
    exact (h.product_bound z (ax z u)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (ax_le z u) (mul_nonneg h.pos.le (scale_nn z))))
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hf := sq_nonneg (A * ‖bond z u‖ - A * scale z * ‖u‖)
  unfold cost moment
  linarith only [mul_le_mul_of_nonneg_left hh (K.nn z),mul_nonneg (K.nn z) hf]

theorem form_integrable (K : Law s b k) (hu : Admits k u) (hv : Admits k v) :
    Integrable (fun z => k z * ⟪bond z u,bond z v⟫) := by
  refine (Integrable.add hu hv).mono' (K.meas.mul (bond_meas u v)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul,Real.norm_of_nonneg (K.nn z)]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (K.nn z)).trans ?_
  unfold cost
  rw [Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖bond z u‖-‖bond z v‖)]) (K.nn z)

#print axioms Cut.admits

end NonLocalLib.Application.C7.Interior
