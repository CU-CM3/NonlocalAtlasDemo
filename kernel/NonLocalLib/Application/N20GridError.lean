module

public import NonLocalLib.Application.N19GradedError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.Grid
open NonLocalLib.Application.N19.Extension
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


-- claim: N20-t3-1@2
/-- Count tensor cells using the horizontal count and choose an explicit
logarithmic height. The network of estimates from N19 applies to the
same cylinder equation in N20, with this scale and this precise count. -/
theorem error (P : Problem S A b e s u V f F)
    (hg : 0 < γ) (grade : 3 ≤ γ*(2*s)) (hm : 0 < M) (hn : 0 < N)
    (hd : 1 ≤ D) {K : ℕ} (tensor : N = K * (M:ℝ))
    (horizontal : (K:ℝ) ≤ (D*M)^n) (hc : 0 ≤ C)
    {W : E} (mem : W ∈ A)
    (interp : ‖trimmed S u-W‖^2 ≤ C^2 * patch s Y γ F M b e (S.B u))
    {L : ℝ} (hl : 0 ≤ L) (large : 1 ≤ log N)
    (scale : ((n:ℝ)+1)⁻¹ ≤ (k/4)*L) (height : Y = L*log N) :
    ‖u-V‖ ≤ (pref k + C*√(gradedFactor s k γ)*D*L^s) *
      (log N)^s*N^(-((n:ℝ)+1)⁻¹)*F := by
  have m : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have d : 0 ≤ D := zero_le_one.trans hd
  have count : N ≤ (D*M)^(n+1) := by
    rw [tensor,pow_succ]
    exact mul_le_mul horizontal (le_mul_of_one_le_left m.le hd) m.le (by positivity)
  have lower : ((n:ℝ)+1)⁻¹ * log N ≤ (k/4)*Y := by
    rw [height,← mul_assoc]
    exact mul_le_mul_of_nonneg_right scale (zero_le_one.trans large)
  exact logRate P hg grade hm hn d count hc mem interp hl large lower height.le

#print axioms error
end NonLocalLib.Application.N20.Grid
