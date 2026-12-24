module

public import NonLocalLib.Application.N19WeightedMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Squared vertical and mixed terms needed in the graded interpolation
estimate, in which the height factor is kept separate from the weight. -/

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
  {q δ : ℝ}

def crossSum (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s q : ℝ) (U : ℝ → H) :=
  ∑' n, ∫ y in Ioi 0, cross b e s q U n y

def curvature (s q : ℝ) (U : ℝ → H) :=
  ∫ y in Ioi 0, y ^ (1-2*s+q) * ‖deriv (deriv U) y‖^2

lemma moment_pos (q k : ℝ) : 0 ≤ Spectral.moment q k := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  unfold decay
  positivity

lemma factor_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ crossFactor s := by
  have := Gamma_pos_of_pos (complement hs).1
  unfold crossFactor
  positivity

namespace Problem

variable (P : Problem S A b e s u V f F)
include P

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H] in
lemma crossBound (hq : 0 < q) :
    crossSum b e s q (S.B u) ≤ crossFactor s * Spectral.moment q (k/2) * F^2 := by
  have cc := factor_pos P.order
  have pm := moment_pos q (k/2)
  let M := fun n => crossFactor s * ((e n)^(1-s) * ⟪b n,f⟫^2)
  let a := fun n => ∫ y in Ioi 0, cross b e s q (S.B u) n y
  have sm : Summable (fun n => M n * Spectral.moment q (k/2)) :=
    (P.reg.mul_left _).mul_right _
  have dom (n) : ‖a n‖ ≤ M n * Spectral.moment q (k/2) := by
    have j := (converges hq (half_pos P.positive)).const_mul (M n)
    apply le_trans _ (integral_const_mul _ _).le
    apply norm_integral_le_of_norm_le j
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact cross_estimate P.order P.eigen P.coeff P.gap ht q n
  refine ((Summable.of_norm_bounded sm dom).tsum_le_tsum
    (fun n => (le_abs_self _).trans (dom n)) sm).trans ?_
  unfold M
  rw [tsum_mul_right,tsum_mul_left,mul_right_comm (crossFactor s)]
  exact mul_le_mul_of_nonneg_left P.regular (mul_nonneg cc pm)

lemma curvatureBound (hd : 0 < δ) (id : δ = q+2*s-2) :
    curvature s q (S.B u) ≤ highConstant s ^ 2 * Spectral.moment δ k * F^2 := by
  have i := verticalGlobal (β := 1-2*s+q) P.order P.eigen P.coeff P.positive P.gap hd
    (by rw [id]; ring)
  exact i.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) P.data 2)
    (mul_nonneg (sq_nonneg _) (moment_pos _ _)))

end Problem

end NonLocalLib.Application.N19.Extension
