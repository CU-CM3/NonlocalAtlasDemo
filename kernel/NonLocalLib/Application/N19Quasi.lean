module

public import NonLocalLib.Application.N19System
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform mesh. We keep the actual integrals in the interpolation
hypothesis: the energy near zero and the pure vertical curvature above h. -/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Extension
open NonLocalLib.Application.N10.Cylinder

variable {E X H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {μ : Measure ℝ} {Y k B d ε : ℝ}

open NonLocalLib.Application.N19.Spectral NonLocalLib.Kernel.Extension Set

variable {S : Slices E X H G μ Y k} {u V : E} {A : Submodule ℝ E}
    {s F C h : ℝ} {b : HilbertBasis ℕ ℝ H} {e : ℕ → ℝ} {f : H}

def uniformFactor (s : ℝ) := 1 + constant s + bottom s + above s

-- claim: N19-t5-1@2
/-- Theorem 5.1, under the local approximation and regularity inputs
(5.2)–(5.3) in integrated form. The power h^s is obtained before
relaxing it to h^(s−ε). Here h controls the width of the bottom patch. -/
theorem quasi (P : Problem S A b e s u V f F) (hc : 0 ≤ C)
    (hh : 0 < h) (small : h ≤ 1) (heightChoice : s * log (1/h) ≤ k*Y/4)
    {W : E} (mem : W ∈ A)
    (interp : ‖trimmed S u - W‖^2 ≤ C^2 *
      (h^2 * (F^2 + regularPart b e s (S.B u)) +
        base s h (S.B u) + h^2 * outer s h (S.B u))) :
    ‖u-V‖ ≤ (pref k + C * √(uniformFactor s)) * h^s * F ∧
    ∀ ε > 0, ‖u-V‖ ≤ (pref k + C * √(uniformFactor s)) * h^(s-ε) * F := by
  have hs := P.order
  have cs := constant_pos hs
  have hb : 0 ≤ bottom s := div_nonneg (sq_nonneg _) (by linarith only [hs.1])
  have ha : 0 ≤ above s := div_nonneg (sq_nonneg _) (by linarith only [hs.2])
  have hu : 0 ≤ uniformFactor s := by unfold uniformFactor; positivity
  have hp := P.pos
  have r : h^2 ≤ h^(2*s) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hh small (by linarith only [hs.2])
  have b₁ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (F^2)) P.part) (sq_nonneg h)
  have q : h^2 * (F^2 + regularPart b e s (S.B u)) ≤
      h^(2*s) * (F^2 + constant s*F^2) :=
    b₁.trans (mul_le_mul_of_nonneg_right r (by positivity))
  have g := (outer_bound hs P.eigen P.coeff hh).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) P.data 2)
      (by positivity : 0 ≤ above s * h^(2*s)))
  have j : ‖trimmed S u-W‖ ≤ C * √(uniformFactor s) * h^s * F := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (interp.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add q (P.baseCost hh)) g) (sq_nonneg C))).trans_eq
    rw [mul_pow _ F,mul_pow _ (h^s),mul_pow C,sq_sqrt hu,
      ← Real.rpow_mul_natCast hh.le, Nat.cast_ofNat, mul_comm s]
    unfold uniformFactor
    ring
  have a : exp (-k*Y/4) ≤ h^s := by
    rw [Real.rpow_def_of_pos hh,exp_le_exp]
    rw [one_div,log_inv] at heightChoice
    linarith
  have p : 0 ≤ pref k := sqrt_nonneg _
  have y := (P.compare mem).trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left a p) P.dual (by positivity) (by positivity)) j)
  rw [← add_mul,← add_mul] at y
  exact ⟨y,fun ε he => y.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh small (sub_le_self s he.le)) (by positivity)) hp)⟩

#print axioms quasi
end NonLocalLib.Application.N19.Extension
