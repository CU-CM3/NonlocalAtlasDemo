module

public import NonLocalLib.Application.N19Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graded interpolation on the cylinder

The mesh weight is chosen before integrating: for nodes
Y(i/M)^γ the step above the bottom patch is controlled by a
multiple of Y^(1/γ) y^(1-1/γ) / M. Squaring adds 2−2/γ to the
weight exponent. The proof requires the interpolation inequality
for the cubic cutoff but no estimate of any of its moment terms.
-/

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

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
    {γ D N : ℝ} {n M : ℕ}

def shift (γ : ℝ) := 2 - 2/γ
def highCost (s k γ : ℝ) :=
  1 + crossFactor s * Spectral.moment (shift γ) (k/2) +
  highConstant s ^ 2 * Spectral.moment (shift γ+2*s-2) k
def gradedFactor (s k γ : ℝ) := 1 + constant s + bottom s + highCost s k γ

def patch (s Y γ F : ℝ) (M : ℕ) (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (U : ℝ → H) :=
  ((M:ℝ)⁻¹)^2 * (F^2 + regularPart b e s U) +
  base s (Y * (M:ℝ)^(-γ)) U +
  (Y^(γ⁻¹)/(M:ℝ))^2 *
    (F^2 + crossSum b e s (shift γ) U + curvature s (shift γ) U)

lemma powers (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < γ) (grade : 3 ≤ γ*(2*s))
    (hy : 1 ≤ Y) (hm : 1 ≤ (M:ℝ)) :
    0 < shift γ ∧ 0 < shift γ+2*s-2 ∧
    (M:ℝ)⁻¹ ≤ Y^s/M ∧ Y^(γ⁻¹)/M ≤ Y^s/M ∧
    (Y * (M:ℝ)^(-γ))^(2*s) ≤ (Y^s/M)^2 := by
  have hi : γ⁻¹ < s := (inv_lt_iff_one_lt_mul₀ hg).mpr (by linarith)
  have a : 0 < (M:ℝ) := by linarith
  have h : 0 < Y := by linarith
  have g : 0 < shift γ+2*s-2 := by
    rw [shift,div_eq_mul_inv]
    linarith
  refine ⟨by linarith only [g,hs.2],g,?_,?_,?_⟩
  · rw [← one_div]
    exact div_le_div_of_nonneg_right (Real.one_le_rpow hy hs.1.le) a.le
  · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hy hi.le) a.le
  · rw [Real.mul_rpow h.le (by positivity),← Real.rpow_mul a.le,div_pow,
      ← Real.rpow_mul_natCast h.le, Nat.cast_ofNat, mul_comm s,
      div_eq_mul_inv,← Real.rpow_two (M:ℝ),← Real.rpow_neg a.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)

lemma highCost_pos (k γ : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ highCost s k γ := by
  exact add_nonneg (add_nonneg zero_le_one (mul_nonneg (factor_pos hs) (moment_pos _ _)))
    (mul_nonneg (sq_nonneg _) (moment_pos _ _))

lemma graded_pos (k γ : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ gradedFactor s k γ :=
  add_nonneg (add_nonneg (add_nonneg zero_le_one (constant_pos hs).le)
    (div_nonneg (sq_nonneg _) (by linarith only [hs.1]))) (highCost_pos k γ hs)

lemma estimate (P : Problem S A b e s u V f F)
    (hg : 0 < γ) (grade : 3 ≤ γ*(2*s)) (hm : 0 < M) :
    patch s Y γ F M b e (S.B u) ≤ (Y^s/M)^2 * (gradedFactor s k γ * F^2) := by
  have t : 1 ≤ Y := by linarith only [P.tall]
  have n : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have m : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have y : 0 < Y := by linarith
  obtain ⟨q,d₀,h₁,h₂,h₃⟩ := powers P.order hg grade t n
  have g := constant_pos P.order
  have bt : 0 ≤ bottom s := div_nonneg (sq_nonneg _) (by linarith only [P.order.1])
  have t₁ := (mul_le_mul_of_nonneg_left (add_le_add (le_refl (F^2)) P.part)
    (sq_nonneg (M:ℝ)⁻¹)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2) (by positivity))
  have t₂ := (P.baseCost (by positivity : 0 < Y*(M:ℝ)^(-γ))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ bt) (sq_nonneg F))
  have c : F^2 + crossSum b e s (shift γ) (S.B u) + curvature s (shift γ) (S.B u)
      ≤ highCost s k γ * F^2 := by
    apply (add_le_add (add_le_add (le_refl (F^2)) (P.crossBound q))
      (P.curvatureBound d₀ rfl)).trans_eq
    unfold highCost
    ring
  have t₃ := (mul_le_mul_of_nonneg_left c (sq_nonneg (Y^(γ⁻¹)/(M:ℝ)))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ 2)
      (mul_nonneg (highCost_pos _ _ P.order) (sq_nonneg _)))
  apply (add_le_add (add_le_add t₁ t₂) t₃).trans_eq
  unfold gradedFactor
  ring

end NonLocalLib.Application.N19.Extension
