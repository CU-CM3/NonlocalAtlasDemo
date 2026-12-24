module

public import NonLocalLib.Application.N19Patch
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


-- claim: N19-t5-4@2
/-- The local approximation hypothesis uses the unresolved moments
before applying any spectral or mesh-rate estimates. Here the error
is measured on the whole cylinder, continuing V by zero above Y. -/
theorem graded (P : Problem S A b e s u V f F)
    (hg : 0 < γ) (grade : 3 ≤ γ*(2*s)) (hm : 0 < M) (hn : 0 < N)
    (hd : 0 ≤ D) (count : N ≤ (D*M)^(n+1)) (hc : 0 ≤ C)
    {W : E} (mem : W ∈ A)
    (interp : ‖trimmed S u-W‖^2 ≤ C^2 * patch s Y γ F M b e (S.B u)) :
    ‖u-V‖ ≤ pref k * exp (-k*Y/4)*(‖P.load‖*‖S.tr‖) +
      (C*√(gradedFactor s k γ)*D)*Y^s*N^(-((n:ℝ)+1)⁻¹)*F := by
  have hu := graded_pos k γ P.order
  have pf := P.pos
  have y : 0 < Y := by linarith only [P.tall]
  have m : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have t : ‖trimmed S u-W‖ ≤ C*√(gradedFactor s k γ)*(Y^s/M)*F := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (interp.trans (mul_le_mul_of_nonneg_left (estimate P hg grade hm)
      (sq_nonneg C))).trans_eq
    rw [mul_pow _ F,mul_pow _ (Y^s/(M:ℝ)),mul_pow C,sq_sqrt hu]
    ring
  have i := NonLocalLib.Kernel.Grading.inverse_layers m hn hd count
  rw [div_eq_mul_inv] at t
  apply (P.compare mem).trans
  apply add_le_add le_rfl
  apply (t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i
      (Real.rpow_nonneg y.le s)) (by positivity)) pf)).trans_eq
  ring

lemma logRate (P : Problem S A b e s u V f F)
    (hg : 0 < γ) (grade : 3 ≤ γ*(2*s)) (hm : 0 < M) (hn : 0 < N)
    (hd : 0 ≤ D) (count : N ≤ (D*M)^(n+1)) (hc : 0 ≤ C)
    {W : E} (mem : W ∈ A)
    (interp : ‖trimmed S u-W‖^2 ≤ C^2 * patch s Y γ F M b e (S.B u))
    {L : ℝ} (hl : 0 ≤ L) (large : 1 ≤ log N)
    (lower : ((n:ℝ)+1)⁻¹ * log N ≤ (k/4)*Y) (upper : Y ≤ L*log N) :
    ‖u-V‖ ≤ (pref k + C*√(gradedFactor s k γ)*D*L^s) *
      (log N)^s*N^(-((n:ℝ)+1)⁻¹)*F := by
  have y : 0 ≤ Y := by linarith only [P.tall]
  have p : 0 ≤ pref k := sqrt_nonneg _
  have g := graded P hg grade hm hn hd count hc mem interp
  rw [show -k*Y/4 = -(k/4)*Y by ring] at g
  apply g.trans
  apply le_trans _ (NonLocalLib.Kernel.Grading.log_balance hn large y hl P.order.1.le p
    (show 0 ≤ C*√(gradedFactor s k γ)*D by positivity) P.pos lower upper)
  exact add_le_add (mul_le_mul_of_nonneg_left P.dual (by positivity)) le_rfl

#print axioms graded
#print axioms logRate
end NonLocalLib.Application.N19.Extension
