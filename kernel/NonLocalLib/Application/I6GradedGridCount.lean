module

public import NonLocalLib.Application.I6GradedCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting actual cells and constructing the discrete tensor space on the weighted cylinder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

variable {L : ℕ → ℝ} {w : ℕ → F} {n i j : ℕ}


def cellNumber (ι : Type*) [Fintype ι] (M : ℕ) : ℝ := Fintype.card (ι × Fin M)

omit [DecidableEq ι] in
theorem number_pos [Nonempty ι] (hM : 0 < M) : 0 < cellNumber ι M := by
  rw [cellNumber,Fintype.card_prod,Fintype.card_fin]
  exact_mod_cast Nat.mul_pos Fintype.card_pos hM

omit [DecidableEq ι] in
theorem number_le {Q : ℝ} (hq : 1 ≤ Q) (hn : (Fintype.card ι:ℝ) ≤ (Q*M)^d) :
    cellNumber ι M ≤ (Q*M)^(d+1) := by
  rw [cellNumber,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_succ]
  have h₀ := (zero_le_one.trans hq)
  exact mul_le_mul hn (le_mul_of_one_le_left (Nat.cast_nonneg _) hq)
    (Nat.cast_nonneg _) (by positivity)

variable [CompleteSpace F] [CompleteSpace H]

abbrev gridSpace (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (γ : ℝ) (M : ℕ) (U : Submodule ℝ F) := (cylinder B S hinj).product γ M U

theorem tensor_grid (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (grade : 3 ≤ γ*(2*s)) (layers : 0 < M) (U : Submodule ℝ F) :
    (cylinder B S hinj).TensorSpace γ M U (gridSpace B S hinj γ M U) :=
  (cylinder B S hinj).product_contains (zero_lt_one.trans (grade_lower S.order grade)) layers U

end Cylinder

end NonLocalLib.Application.I6.Graded
