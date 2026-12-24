module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted resolvent integrals

Integrability at the two endpoints, the change of variables t ↦ 1/t
on the tail, and scaling of the scalar resolvent are independent of the
operator whose fractional power is sought. The vector-valued statements
apply in particular to bounded operators with their operator norm.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Kernel.Resolvent

open MeasureTheory Set Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β M : ℝ} {F G : ℝ → E}

def weighted (β : ℝ) (F : ℝ → E) (t : ℝ) : E := t ^ (2 * β - 1) • F t

lemma measurable_weighted (β : ℝ) (hF : StronglyMeasurable F) :
    StronglyMeasurable (weighted β F) :=
  (measurable_id.pow_const (2 * β - 1)).stronglyMeasurable.smul hF

/-- Boundedness of the family at zero is sufficient when β > 0. -/
theorem integrable_unit (hβ : 0 < β) (hF : StronglyMeasurable F)
    (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖F t‖ ≤ M) :
    IntegrableOn (weighted β F) (Ioc 0 1) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (2 * β - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine (hi.mul_const M).mono' (measurable_weighted β hF).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
  exact mul_le_mul_of_nonneg_left (h0 t ht) (Real.rpow_nonneg ht.1.le _)

/-- A t⁻² operator bound controls the tail of the weighted integral for β < 1. -/
theorem integrable_tail (hβ : β < 1) (hF : StronglyMeasurable F)
    (htail : ∀ t > 1, ‖F t‖ ≤ M / t ^ 2) :
    IntegrableOn (weighted β F) (Ioi 1) := by
  have hi := integrableOn_Ioi_rpow_of_lt (by linarith : 2 * β - 1 - 2 < -1)
    (by norm_num : (0 : ℝ) < 1)
  refine (hi.mul_const M).mono' (measurable_weighted β hF).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 := zero_lt_one.trans (show 1 < t from ht)
  rw [weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  refine (mul_le_mul_of_nonneg_left (htail t ht) (Real.rpow_nonneg ht0.le _)).trans_eq ?_
  rw [Real.rpow_sub ht0 (2 * β - 1) 2, Real.rpow_two]
  ring

lemma unit_union_tail : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
  rw [Ioc_union_Ioi (le_max_right _ _), min_eq_left zero_le_one]

theorem integrable (hβ : β ∈ Ioo (0 : ℝ) 1) (hF : StronglyMeasurable F)
    (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖F t‖ ≤ M)
    (htail : ∀ t > 1, ‖F t‖ ≤ M / t ^ 2) :
    IntegrableOn (weighted β F) (Ioi 0) := by
  rw [← unit_union_tail]
  exact (integrable_unit hβ.1 hF h0).union (integrable_tail hβ.2 hF htail)

lemma inv_image_unit : (fun t : ℝ => t⁻¹) '' Ioo 0 1 = Ioi 1 := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (one_lt_inv₀ hy.1).mpr hy.2
  · intro ht
    have h : 1 < t := ht
    exact ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans h), inv_lt_one_of_one_lt₀ h⟩, inv_inv _⟩

/-- Invert the integration variable on (1,∞). The two unit-interval
exponents are β and 1−β. The identity relating F and G is needed only
at positive arguments. -/
theorem split (hi : IntegrableOn (weighted β F) (Ioi 0))
    (hfg : ∀ t > 0, F t⁻¹ = t ^ 2 • G t) :
    (∫ t in Ioi 0, weighted β F t) =
      (∫ t in Ioc 0 1, weighted β F t) + ∫ t in Ioc 0 1, weighted (1 - β) G t := by
  have h0 := hi.mono_set (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)
  have htail := hi.mono_set (show Ioi (1 : ℝ) ⊆ Ioi 0 from fun _ h => zero_lt_one.trans h)
  rw [← unit_union_tail, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h0 htail]
  congr 1
  have hJac := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun t => t⁻¹) (f' := fun t => -(t ^ 2)⁻¹) measurableSet_Ioo
    (fun t ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt)
    (fun _ _ _ _ h => inv_injective h) (weighted β F)
  rw [inv_image_unit] at hJac
  refine hJac.trans ((setIntegral_congr_fun measurableSet_Ioo ?_).trans
    (setIntegral_congr_set Ioo_ae_eq_Ioc))
  intro t ht
  change |-(t ^ 2)⁻¹| • weighted β F t⁻¹ = weighted (1 - β) G t
  rw [weighted, weighted, hfg t ht.1, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht.1)),
    Real.inv_rpow ht.1.le, show 2 * (1 - β) - 1 = -(2 * β - 1) by ring,
    Real.rpow_neg ht.1.le, ← mul_smul, ← mul_smul]
  congr 1
  have ht0 := ht.1
  field_simp

/-- Scalar response of the first resolvent on an eigenvector with eigenvalue a. -/
def scalar (a t : ℝ) : ℝ := a / (a + t ^ 2)

def constant (β : ℝ) : ℝ := ∫ t in Ioi 0, weighted β (scalar 1) t

theorem constant_pos (hβ : β ∈ Ioo (0 : ℝ) 1) : 0 < constant β := by
  have hsm : StronglyMeasurable (scalar 1) :=
    (measurable_const.div (measurable_const.add (measurable_id.pow_const 2))).stronglyMeasurable
  have hi : IntegrableOn (weighted β (scalar 1)) (Ioi 0) := by
    apply integrable hβ hsm (M := 1)
    · intro t _
      rw [scalar, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
    · intro t ht
      have ht0 := zero_lt_one.trans ht
      rw [scalar, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (sq_pos_of_pos ht0) (le_add_of_nonneg_left zero_le_one)
  have hp (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 < weighted β (scalar 1) t := by
    rw [weighted, scalar, smul_eq_mul]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (by positivity)
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] weighted β (scalar 1) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hp t ht).le
  rw [constant, setIntegral_pos_iff_support_of_nonneg_ae hpos hi]
  refine lt_of_lt_of_le (isOpen_Ioi.measure_pos volume
    (show (Ioi (0 : ℝ)).Nonempty from ⟨1, zero_lt_one⟩)) (measure_mono ?_)
  exact fun t ht => ⟨(hp t ht).ne', ht⟩

/-- Scaling by √a diagonalizes the weighted integral. -/
theorem scalar_integral (β : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi 0, weighted β (scalar a) t) = a ^ β * constant β := by
  have hs := Real.sqrt_pos.mpr ha
  have h := integral_comp_mul_left_Ioi' (weighted β (scalar a)) 0 hs
  rw [mul_zero, smul_eq_mul] at h
  rw [← h, constant, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have he : scalar a (√a * t) = scalar 1 t := by
    rw [scalar, scalar, mul_pow, Real.sq_sqrt ha.le]
    field_simp
  have hx : √a * (√a) ^ (2 * β - 1) = a ^ β := by
    rw [mul_comm, ← Real.rpow_add_one hs.ne', sub_add_cancel, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ha.le, show 1 / 2 * (2 * β) = β by ring]
  change √a * weighted β (scalar a) (√a * t) = a ^ β * weighted β (scalar 1) t
  rw [weighted, weighted, he, smul_eq_mul, smul_eq_mul, Real.mul_rpow hs.le
    (show 0 ≤ t from (show 0 < t from ht).le)]
  calc
    _ = (√a * (√a) ^ (2 * β - 1)) * (t ^ (2 * β - 1) * scalar 1 t) := by ring
    _ = _ := by rw [hx]

end NonLocalLib.Kernel.Resolvent
