module

public import NonLocalLib.Application.N19GradedError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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


-- claim: N19-t7-1@2
/-- The energy includes the coefficient-weighted horizontal form,
reaction and vertical derivative. Q recovers the usual weighted gradient.
Two-sided ellipticity and the Poincaré bound are inputs in squared form. -/
theorem operators (P : Problem S A b e s u V f F)
    (hg : 0 < γ) (grade : 3 ≤ γ*(2*s)) (hm : 0 < M) (hn : 0 < N)
    (hd : 0 ≤ D) (count : N ≤ (D*M)^(n+1)) (hc : 0 ≤ C)
    {W : E} (mem : W ∈ A)
    (interp : ‖trimmed S u-W‖^2 ≤ C^2 * patch s Y γ F M b e (S.B u))
    {L : ℝ} (hl : 0 ≤ L) (large : 1 ≤ log N)
    (lower : ((n:ℝ)+1)⁻¹ * log N ≤ (k/4)*Y) (upper : Y ≤ L*log N)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (Q : E →L[ℝ] Z)
    {a b₁ : ℝ} (ha : 0 < a) (hb : 0 ≤ b₁)
    (lowerEnergy : ∀ w, a * ‖Q w‖^2 ≤ ‖w‖^2)
    (upperEnergy : ∀ w, ‖w‖^2 ≤ b₁ * ‖Q w‖^2) :
    ‖S.tr u - S.tr V‖ ≤ ‖S.tr‖ * √b₁ * ‖Q u - Q V‖ ∧
    ‖Q u - Q V‖ ≤ (pref k + C*√(gradedFactor s k γ)*D*L^s) *
      (log N)^s*N^(-((n:ℝ)+1)⁻¹)*F / √a := by
  rw [← map_sub,← map_sub]
  have bnd : ‖u-V‖ ≤ √b₁ * ‖Q (u-V)‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hb]
    exact upperEnergy _
  have small : ‖Q (u-V)‖ * √a ≤ ‖u-V‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,sq_sqrt ha.le,mul_comm]
    exact lowerEnergy _
  constructor
  · rw [mul_assoc]
    exact (S.tr.le_opNorm _).trans (mul_le_mul_of_nonneg_left bnd (norm_nonneg _))
  · exact (le_div_iff₀ (by positivity : 0 < √a)).mpr (small.trans
      (logRate P hg grade hm hn hd count hc mem interp hl large lower upper))

#print axioms operators
end NonLocalLib.Application.N19.Extension
