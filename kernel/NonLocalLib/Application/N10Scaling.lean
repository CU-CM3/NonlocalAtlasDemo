module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N10 §12.2 · Two condition estimates
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N10.Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generalized eigenvalue of the stiffness form relative to the positive
comparison operator. This avoids treating a left-scaled matrix as symmetric. -/
def Pair (A D : E →ₗ[ℝ] E) (r : ℝ) : Prop :=
  ∃ x, x ≠ 0 ∧ A x = r • D x

theorem enclosed {A D : E →ₗ[ℝ] E} {r a b : ℝ}
    (hd : ∀ x, x ≠ 0 → 0 < ⟪D x, x⟫)
    (h : ∀ x, a * ⟪D x, x⟫ ≤ ⟪A x, x⟫ ∧ ⟪A x, x⟫ ≤ b * ⟪D x, x⟫)
    (p : Pair A D r) : a ≤ r ∧ r ≤ b := by
  obtain ⟨x,hx,he⟩ := p
  specialize h x
  rw [he, real_inner_smul_left] at h
  exact ⟨le_of_mul_le_mul_right h.1 (hd _ hx), le_of_mul_le_mul_right h.2 (hd _ hx)⟩

#print axioms enclosed

theorem spread {A D : E →ₗ[ℝ] E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ x, x ≠ 0 → 0 < ⟪D x, x⟫)
    (h : ∀ x, a * ⟪D x, x⟫ ≤ ⟪A x, x⟫ ∧ ⟪A x, x⟫ ≤ b * ⟪D x, x⟫) :
    ∀ r s, Pair A D r → Pair A D s → r / s ≤ b / a := by
  intro r s hr hs
  have hr' := (enclosed hd h hr).2
  have hs' := (enclosed hd h hs).1
  exact (div_le_div_iff₀ (ha.trans_le hs') ha).mpr
    ((mul_le_mul_of_nonneg_right hr' ha.le).trans (mul_le_mul_of_nonneg_left hs' hb.le))

#print axioms spread

-- claim: N10-result-6@1
/-- Given the two form estimates in §12.2, p. 73, bound every eigenvalue
ratio before and after scaling, in particular the extreme ratio. Write
q = N_h^(2s/d), m = d−2s. The diagonal estimate uses D as the metric.
Deriving the two form bounds from mesh regularity remains separate. -/
theorem twoRates (A D : E →ₗ[ℝ] E) {c C q m h hmin : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hq : 0 < q) (hh : 0 < h) (hm : 0 < hmin)
    (hd : ∀ x, x ≠ 0 → 0 < ⟪D x, x⟫)
    (raw : ∀ x, c/q * hmin^m * ⟪x,x⟫ ≤ ⟪A x,x⟫ ∧
      ⟪A x,x⟫ ≤ C * h^m * ⟪x,x⟫)
    (scaled : ∀ x, c/q * ⟪D x,x⟫ ≤ ⟪A x,x⟫ ∧ ⟪A x,x⟫ ≤ C * ⟪D x,x⟫) :
    (∀ r s, Pair A LinearMap.id r → Pair A LinearMap.id s →
      r / s ≤ C/c * (h/hmin)^m * q) ∧
    (∀ r s, Pair A D r → Pair A D s → r / s ≤ C/c * q) := by
  constructor
  · have a : 0 < c/q * hmin^m := by positivity
    have b : 0 < C * h^m := by positivity
    have hi : ∀ x, x ≠ (0:E) → 0 < ⟪(LinearMap.id : E →ₗ[ℝ] E) x,x⟫ :=
      fun x hx => real_inner_self_pos.mpr hx
    have aux : C * h^m / (c/q * hmin^m) = C/c * (h/hmin)^m * q := by
      rw [Real.div_rpow hh.le hm.le]
      have : 0 < hmin^m := by positivity
      field_simp
    rw [← aux]
    exact spread a b hi raw
  · have aux : C / (c/q) = C/c * q := by field_simp
    rw [← aux]
    exact spread (div_pos hc hq) hC hd scaled

#print axioms twoRates

end NonLocalLib.Application.N10.Scaling
