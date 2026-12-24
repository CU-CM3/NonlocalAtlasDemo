module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The double obstacle, weak testing and a local selection rule

The measurable comparison function maximizes the linear load on the box.
We do not constrain the comparison functions to preserve the mean. A mass
multiplier, if needed, must already be included in the driving field.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Obstacle

open Set MeasureTheory Filter

/-- A multivalued sign. At zero, all admissible values are allowed. -/
def Selects (g u : ℝ) : Prop :=
  u ∈ Icc (-1 : ℝ) 1 ∧ (0 < g → u = 1) ∧ (g < 0 → u = -1)

theorem at_zero (u : ℝ) : Selects 0 u ↔ u ∈ Icc (-1 : ℝ) 1 := by
  simp [Selects]

theorem pure {g u : ℝ} (sel : Selects g u) (hne : g ≠ 0) : u = -1 ∨ u = 1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (sel.2.2 h)
  · exact Or.inr (sel.2.1 h)

/-- The normal inequality at one point, with an unconstrained box test. -/
theorem selects_iff {g u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    Selects g u ↔ ∀ v ∈ Icc (-1 : ℝ) 1, g * (v - u) ≤ 0 := by
  constructor
  · intro sel v hv
    rcases lt_trichotomy 0 g with h | h | h
    · rw [sel.2.1 h]
      exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr hv.2)
    · rw [← h, zero_mul]
    · rw [sel.2.2 h]
      exact mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr hv.1)
  · intro test
    refine ⟨hu, fun hg => hu.2.antisymm ?_, fun hg => le_antisymm ?_ hu.1⟩
    · by_contra! h
      exact (not_lt_of_ge (test 1 ⟨by norm_num, le_rfl⟩))
        (mul_pos hg (sub_pos.mpr h))
    · by_contra! h
      exact (not_lt_of_ge (test (-1) ⟨le_rfl, by norm_num⟩))
        (mul_pos_of_neg_of_neg hg (sub_neg.mpr h))

theorem monotone {a b u v : ℝ} (ha : Selects a u) (hb : Selects b v) :
    0 ≤ (a - b) * (u - v) := by
  linarith only [(selects_iff ha.1).mp ha v hb.1, (selects_iff hb.1).mp hb u ha.1]

/-- One measurable maximizer, with a fixed choice at zero. -/
def endpoint (s : ℝ) : ℝ := if 0 < s then 1 else -1

theorem endpoint_selects (s : ℝ) : Selects s (endpoint s) := by
  unfold endpoint Selects
  split_ifs with h
  · exact ⟨⟨by norm_num, le_rfl⟩, fun _ => rfl, fun hh => (not_lt_of_ge h.le hh).elim⟩
  · exact ⟨⟨le_rfl, by norm_num⟩, fun hp => (h hp).elim, fun _ => rfl⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g u : X → ℝ}

/-- The admissible tests do not depend on representatives of null sets. -/
def Weak (μ : Measure X) (g u : X → ℝ) : Prop :=
  ∀ v : X → ℝ, Measurable v → (∀ᵐ x ∂μ, v x ∈ Icc (-1 : ℝ) 1) →
    (∫ x, g x * (v x - u x) ∂μ) ≤ 0

/-- Exact equivalence with the pointwise rule. The forward direction proves
integrability of the maximizing test from the L¹ load and the obstacle bound. -/
theorem weak_iff (hg : Measurable g) (hi : Integrable g μ) (hu : Measurable u)
    (box : ∀ᵐ x ∂μ, u x ∈ Icc (-1 : ℝ) 1) :
    Weak μ g u ↔ ∀ᵐ x ∂μ, Selects (g x) (u x) := by
  constructor
  · intro weak
    let v := fun x => endpoint (g x)
    have hv : Measurable v :=
      Measurable.ite (measurableSet_lt measurable_const hg) measurable_const measurable_const
    have hbox : ∀ x, v x ∈ Icc (-1 : ℝ) 1 := fun x => (endpoint_selects (g x)).1
    let f := fun x => g x * (v x - u x)
    have hfi : Integrable f μ := by
      apply (hi.abs.mul_const 2).mono' (hg.mul (hv.sub hu)).aestronglyMeasurable
      filter_upwards [box] with x hx
      change ‖g x * (v x - u x)‖ ≤ |g x| * 2
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(hbox x).1, hx.2], by linarith [(hbox x).2, hx.1]⟩
    have hf : 0 ≤ᵐ[μ] f := by
      filter_upwards [box] with x hx
      change 0 ≤ g x * (endpoint (g x) - u x)
      have sel := endpoint_selects (g x)
      linarith only [(selects_iff sel.1).mp sel _ hx]
    have zero : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hf hfi).mp
      (le_antisymm (weak v hv (Eventually.of_forall hbox)) (integral_nonneg_of_ae hf))
    filter_upwards [box, zero] with x hx hz
    apply (selects_iff hx).mpr
    intro w hw
    have sel := endpoint_selects (g x)
    change g x * (endpoint (g x) - u x) = 0 at hz
    linarith only [(selects_iff sel.1).mp sel w hw, hz]
  · intro sel v _ hbox
    apply integral_nonpos_of_ae
    filter_upwards [sel, hbox] with x hx hv
    exact (selects_iff hx.1).mp hx _ hv

/-- Coercivity after permitting an error involving two different norms.
The strict discriminant inequality is in product form and covers C = 0. -/
theorem gap {a b x y C : ℝ} (ha : 0 < a) (small : C ^ 2 < 4 * a * b)
    (mixed : a * x ^ 2 + b * y ^ 2 ≤ C * x * y) : y = 0 := by
  by_contra hn
  have h := mul_lt_mul_of_pos_right small (sq_pos_of_ne_zero hn)
  nlinarith only [h, mul_le_mul_of_nonneg_left mixed ha.le, sq_nonneg (2 * a * x - C * y)]

end NonLocalLib.Kernel.Obstacle
