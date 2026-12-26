module

public import NonLocalLib.Application.E6ContinueLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · From one small uniform time increment to a derivative bound

For the linear semigroup, twice a first difference is a longer
difference minus a second difference. The latter factors as two
half-time increments. This gives a direct dyadic bootstrap, requiring
only a fixed bound 1/4 at sufficiently small relative increments.
No heat kernel formula or multiplier theorem is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Linear

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {J : Resolver μ} {T : Flow (bounded μ)} {s t h : ℝ}

variable {δ : ℝ}

/-- A uniform, relative small-time estimate on the full L¹ unit ball. -/
def Small (T : Flow (bounded μ)) (δ : ℝ) : Prop :=
  ∀ t h : ℝ, 0 < t → 0 < h → h ≤ δ*t → ∀ u : Lp ℝ 1 μ,
    ‖S T (t+h) u - S T t u‖ ≤ ‖u‖/4

theorem double (hT : BoundedFlow κ 1 J T) (ht : 0 < t) (hh : 0 < h)
    (u : Lp ℝ 1 μ) :
    2 * ‖S T (t+h) u - S T t u‖ ≤ ‖S T (t+2*h) u - S T t u‖ +
      ‖S T (t/2+h) (S T (t/2+h) u-S T (t/2) u) -
        S T (t/2) (S T (t/2+h) u-S T (t/2) u)‖ := by
  let v := S T (t/2+h) u-S T (t/2) u
  have h₀ := half_pos ht
  have h₁ := add_pos h₀ hh
  have he : (2:ℝ) • (S T (t+h) u-S T t u) =
      (S T (t+2*h) u-S T t u) - (S T (t/2+h) v-S T (t/2) v) := by
    unfold v
    rw [sub hT h₁,sub hT h₀,compose T h₁.le h₁.le,compose T h₁.le h₀.le,
      compose T h₀.le h₁.le,compose T h₀.le h₀.le,show t/2+h+(t/2+h) = t+2*h by ring,
      show t/2+h+t/2 = t+h by ring,show t/2+(t/2+h) = t+h by ring,add_halves,two_smul]
    abel
  have h₂ := norm_sub_le (S T (t+2*h) u-S T t u) (S T (t/2+h) v-S T (t/2) v)
  rw [← he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h₂
  exact h₂

theorem fraction {x : ℝ} (hx : 0 < x) (hh : 0 < h) :
    2*h/(x+2*(2*h))+(2*h/(x+2*(2*h)))^2 ≤ 2*(h/(x+2*h)) := by
  field_simp
  nlinarith only [pow_pos hh 3, sq_nonneg h,hh]

theorem improve (hT : BoundedFlow κ 1 J T) (hδ : 0 < δ) (hs : Small T δ)
    (n : ℕ) (ht : 0 < t) (hh : 0 < h) (hb : h ≤ δ*t) (hn : δ*t ≤ 2^n*h)
    (u : Lp ℝ 1 μ) :
    ‖S T (t+h) u-S T t u‖ ≤ h/(δ*t+2*h)*‖u‖ := by
  induction n generalizing t h u with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have hw : (1:ℝ)/4 ≤ h/(δ*t+2*h) := by
      rw [le_div_iff₀ (by positivity : 0 < δ*t+2*h)]
      linarith only [hn,hh]
    apply (hs t h ht hh hb u).trans
    linarith only [mul_le_mul_of_nonneg_right hw (norm_nonneg u)]
  | succ n ih =>
    by_cases h₀ : δ*t ≤ 2*h
    · have hw : (1:ℝ)/4 ≤ h/(δ*t+2*h) := by
        rw [le_div_iff₀ (by positivity : 0 < δ*t+2*h)]
        linarith only [h₀]
      apply (hs t h ht hh hb u).trans
      linarith only [mul_le_mul_of_nonneg_right hw (norm_nonneg u)]
    have hh' := le_of_not_ge h₀
    rw [pow_succ] at hn
    let v := S T (t/2+h) u-S T (t/2) u
    let q := 2*h/(δ*t+2*(2*h))
    have hp : 0 ≤ q := by unfold q; positivity
    have H (w : Lp ℝ 1 μ) : ‖S T (t/2+h) w-S T (t/2) w‖ ≤ q*‖w‖ := by
      have hq : h/(δ*(t/2)+2*h) = q := by unfold q; field_simp
      rw [← hq]
      exact ih (half_pos ht) hh (by linarith only [hh']) (by linarith only [hn]) w
    have hw : ‖S T (t+2*h) u-S T t u‖ ≤ q*‖u‖ :=
      ih ht (by positivity) hh' (by linarith only [hn]) u
    have hv := (H v).trans (mul_le_mul_of_nonneg_left (H u) hp)
    have hi := (double hT ht hh u).trans (add_le_add hw hv)
    have hf : q + q^2 ≤ 2*(h/(δ*t+2*h)) := fraction (mul_pos hδ ht) hh
    linarith only [hi,mul_le_mul_of_nonneg_right hf (norm_nonneg u)]

theorem lipschitz (hT : BoundedFlow κ 1 J T) (hδ : 0 < δ) (hs : Small T δ)
    {a : ℝ} (ha : 0 < a) (u : Lp ℝ 1 μ) (ht : a ≤ t) (hst : t ≤ s) :
    ‖S T s u-S T t u‖ ≤ (2*‖u‖/(δ*a))*(s-t) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have ht' := ha.trans_le ht
  have hh := sub_pos.mpr hlt
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hδ ha)]
  by_cases hb : s-t ≤ δ*t
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (δ*t/(s-t)) (by norm_num : (1:ℝ)<2)
    have hi := improve hT hδ hs n ht' hh hb ((div_lt_iff₀ hh).mp hn).le u
    rw [add_sub_cancel,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < δ*t+2*(s-t))] at hi
    have h₀ : δ*a ≤ δ*t+2*(s-t) := by
      linarith only [mul_le_mul_of_nonneg_left ht hδ.le,hh]
    linarith only [hi,mul_le_mul_of_nonneg_left h₀ (norm_nonneg (S T s u-S T t u)),
      mul_nonneg hh.le (norm_nonneg u)]
  have hi := (norm_sub_le _ _).trans (add_le_add (norm_le hT (ht'.trans hlt) u)
    (norm_le hT ht' u))
  have h₀ := (mul_le_mul_of_nonneg_left ht hδ.le).trans (le_of_not_ge hb)
  linarith only [mul_le_mul_of_nonneg_right hi (mul_pos hδ ha).le,
    mul_le_mul_of_nonneg_left h₀ (norm_nonneg u)]

#print axioms lipschitz

end Linear

end NonLocalLib.Application.E6Continue
