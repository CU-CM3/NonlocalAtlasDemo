module

public import NonLocalLib.Application.F4InteriorLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, positive-part truncation with an explicit nonlocal error

At interior points where the original function is nonnegative,
the positive part changes only the exterior tail. The exact loss is
controlled by the two translated negative masses and the upper
slope of the extremal operator.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v q : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

def debt (σ : ℝ) (u : X → ℝ) (x z : X) := weight σ z * max (-(u (x+z))) 0

structure Drain (σ : ℝ) (u : X → ℝ) (x : X) (T : ℝ) : Prop where
  finite : Integrable (debt σ u x)
  bound : (2-σ) * (∫ z, debt σ u x z) ≤ T

def positive (u : X → ℝ) (z : X) := max (u z) 0

theorem debt_nonneg (σ : ℝ) (u : X → ℝ) (x z : X) : 0 ≤ debt σ u x z :=
  mul_nonneg (weight_nonneg _ _) (le_max_right _ _)

theorem debt_meas (σ : ℝ) (hu : Measurable u) (x : X) : Measurable (debt σ u x) := by
  have hm := weight_measurable (E := X) σ
  unfold debt
  fun_prop

theorem positive_data (hu : Measurable u) (hb : ∀ z, u z ≤ B) : Datum (positive u) := by
  refine ⟨hu.max measurable_const,|B|+1,by positivity,?_⟩
  intro z
  rw [positive,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((hb z).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    (by positivity)

theorem lift_mix (hab : a ≤ b) {d t : ℝ} (hd : 0 ≤ d) :
    mix a b (t+d) ≤ mix a b t + b*d := by
  unfold mix
  rcases le_total 0 t with ht|ht
  · have htd := add_nonneg ht hd
    rw [max_eq_left htd,max_eq_right (neg_nonpos.mpr htd),
      max_eq_left ht,max_eq_right (neg_nonpos.mpr ht)]
    nlinarith
  rw [max_eq_right ht,max_eq_left (neg_nonneg.mpr ht)]
  rcases le_total 0 (t+d) with htd|htd
  · rw [max_eq_left htd,max_eq_right (neg_nonpos.mpr htd)]
    nlinarith [mul_le_mul_of_nonneg_right hab htd]
  rw [max_eq_right htd,max_eq_left (neg_nonneg.mpr htd)]
  linarith

theorem patch_positive (hd : closedBall x r ⊆ Ω) (hn : ∀ w ∈ Ω, 0 ≤ u w)
    (q : X → ℝ) (z : X) :
    patch (positive u) q x r z = patch u q x r z + max (-(u z)) 0 := by
  unfold patch
  split
  next hz =>
    rw [max_eq_right (neg_nonpos.mpr (hn _ (hd (ball_subset_closedBall hz)))),add_zero]
  unfold positive
  rcases le_total 0 (u z) with hp|hp
  · rw [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp),add_zero]
  rw [max_eq_right hp,max_eq_left (neg_nonneg.mpr hp),add_neg_cancel]

theorem positive_loss (hd : closedBall x r ⊆ Ω) (hn : ∀ w ∈ Ω, 0 ≤ u w)
    (hab : a ≤ b) (hr : 0 < r) (q : X → ℝ) (z : X) :
    integrand a b σ (patch (positive u) q x r) x z ≤
      integrand a b σ (patch u q x r) x z + b * (debt σ u x z + debt σ u x (-z)) := by
  let d := max (-(u (x+z))) 0 + max (-(u (x-z))) 0
  have hd' : 0 ≤ d := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have he : delta (patch (positive u) q x r) x z = delta (patch u q x r) x z + d := by
    rw [delta_eq,delta_eq,patch_positive hd hn q (x+z),patch_positive hd hn q (x-z)]
    have h : patch (positive u) q x r x = patch u q x r x := by simp [patch,hr]
    rw [h]
    unfold d
    ring
  rw [integrand,integrand,he,debt,debt,← sub_eq_add_neg,
    show weight σ (-z) = weight σ z by simp [weight]]
  apply le_trans (mul_le_mul_of_nonneg_left (lift_mix hab hd') (weight_nonneg _ _))
  unfold d
  exact le_of_eq (by ring)

theorem Lower.positive_part [NeZero n] (hu : Lower a b σ C u Ω)
    (hn : ∀ w ∈ Ω, 0 ≤ u w) (hbnd : ∀ w, u w ≤ B)
    (hσ : 0 < σ) (hσ' : σ < 2) (ha : 0 < a) (hab : a ≤ b)
    (herr : ∀ w ∈ Ω, Drain σ u w T) :
    Lower a b σ (C+2*b*T) (positive u) Ω := by
  have hp := positive_data hu.meas hbnd
  have heq w (hw : w ∈ Ω) : positive u w = u w := max_eq_left (hn _ hw)
  refine ⟨hp.meas,?_,?_⟩
  · intro x hx m hm
    have hm' : m < u x := by rw [← heq _ hx]; exact hm
    filter_upwards [hu.lsc x hx m hm'] with z hz
    exact lt_of_lt_of_le hz (le_max_left _ _)
  intro x hx r hr hd q hq he ht
  have hi := integrable_lower hσ hσ' (patch_data hp hq) (patch_smooth hq hr _) a b
  refine ⟨hi,?_⟩
  obtain ⟨hi',hu'⟩ := hu.tests _ hx _ hr hd q hq (he.trans (heq _ hx))
    (fun z hz h => (ht z hz h).trans_eq (heq _ (hd (ball_subset_closedBall hz))))
  have ht' := (herr x hx).finite
  have ht'' : Integrable (fun z => debt σ u x (-z)) := ht'.comp_neg
  have hb : 0 < b := ha.trans_le hab
  have hj := integral_mono hi (hi'.add ((ht'.fun_add ht'').const_mul b))
    (fun z => positive_loss hd hn hab hr q z)
  change (∫ z, integrand a b σ (patch (positive u) q x r) x z) ≤
    ∫ z, integrand a b σ (patch u q x r) x z +
      b * (debt σ u x z + debt σ u x (-z)) at hj
  rw [integral_add hi' ((ht'.fun_add ht'').const_mul b),integral_const_mul,
    integral_add ht' ht'',integral_neg_eq_self] at hj
  unfold extremal at hu' ⊢
  linarith [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hσ'.le),
    mul_le_mul_of_nonneg_left (herr x hx).bound hb.le]

#print axioms Lower.positive_part

end NonLocalLib.Application.F4.Weak
