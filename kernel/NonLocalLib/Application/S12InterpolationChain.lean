module

public import NonLocalLib.Application.S12InterpolationTranslated
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · A translation chain for spline correlations

The three translates at 0, n s and (n+1) s have positive
Gram form. Testing with weights 1, −(n+1), n bounds the
loss after n translations by n² times the one-step loss.
No sign assumption on the scalar coefficient array is used.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {κ : Type*} [Fintype κ]

def loss (h : ι → ℝ) (X : κ → ι → ℤ) (a : κ → ℝ) (s : ι → ℝ) :=
  correlation h X a 0 - correlation h X a s

omit [DecidableEq ι] in
theorem loss_nonneg (m : Mesh h Hmax) (X : κ → ι → ℤ) (a : κ → ℝ) (s : ι → ℝ) :
    0 ≤ loss h X a s := by
  have q := correlation_gram m X a ![0,s] ![(1:ℝ),-1]
  simp [Fin.sum_univ_succ,correlation_neg] at q
  unfold loss
  linarith

omit [DecidableEq ι] in
theorem loss_chain_step (m : Mesh h Hmax) (X : κ → ι → ℤ) (a : κ → ℝ)
    (s : ι → ℝ) (n : ℕ) :
    n * loss h X a ((n+1) • s) ≤
      ((n:ℝ)+1)*loss h X a (n • s) + n*((n:ℝ)+1)*loss h X a s := by
  let y := n • s
  have q := correlation_gram m X a ![0,y,y+s] ![(1:ℝ),-((n:ℝ)+1),(n:ℝ)]
  simp [Fin.sum_univ_succ,correlation_neg] at q
  rw [← neg_add_rev y s,correlation_neg] at q
  unfold y at q
  unfold loss
  rw [succ_nsmul]
  linarith only [q]

omit [DecidableEq ι] in
theorem loss_chain (m : Mesh h Hmax) (X : κ → ι → ℤ) (a : κ → ℝ)
    (s : ι → ℝ) (n : ℕ) :
    loss h X a (n • s) ≤ (n:ℝ)^2 * loss h X a s := by
  induction n with
  | zero => simp [loss]
  | succ n ih =>
    by_cases z : n = 0
    · simp [z]
    have p : 0 < (n:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ p
    refine (loss_chain_step m X a s n).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (n:ℝ)+1))
      le_rfl).trans_eq ?_
    push_cast
    ring

#print axioms loss_chain

end NonLocalLib.Application.S12.Interpolation
