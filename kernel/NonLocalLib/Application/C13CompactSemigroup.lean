module

public import NonLocalLib.Application.C9ScaleIdentification
public import NonLocalLib.Application.C9EmbeddingSobolev
public import NonLocalLib.Application.C9MorreyRepresentative
public import NonLocalLib.Application.C13VariationTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bessel semigroup on the full Lᵖ scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)] [NeZero n]

omit [NeZero n] in
theorem join_L2 (hs : 0 < s) (ht : 0 < t) (w : Field n) :
    J n (s+t) w = J n s (J n t w) := by
  apply trans_inj
  apply Lp.ext
  filter_upwards [(bessel_symbol (add_pos hs ht).le).apply w,
    (bessel_symbol hs.le).apply (J n t w),(bessel_symbol ht.le).apply w] with ξ h1 h2 h3
  change trans n (J n (s+t) w) ξ = _ at h1
  change trans n (J n s (J n t w)) ξ = _ at h2
  change trans n (J n t w) ξ = _ at h3
  rw [h1,h2,h3,← mul_assoc]
  congr 1
  unfold bessel mask
  rw [show -((s+t)/2) = -(s/2) + -(t/2) by ring,
    Real.rpow_add (by unfold freqSq; positivity),Complex.ofReal_mul]

omit [NeZero n] in
theorem join (hs : 0 < s) (ht : 0 < t) (hp : 1 < p) (w : LpR n p) :
    smoothOp n p (add_pos hs ht) w = smoothOp n p hs (smoothOp n p ht w) := by
  refine (inclusion_dense n p).induction_on (p:=fun v =>
    smoothOp n p (add_pos hs ht) v = smoothOp n p hs (smoothOp n p ht v)) w
      (isClosed_eq (smoothOp _ _ _).continuous
        ((smoothOp _ _ _).continuous.comp (smoothOp _ _ _).continuous)) ?_
  intro U
  have h : InP p (U.val : X → ℝ) := U.property
  change smoothOp n p (add_pos hs ht) (packP U.val h) =
    smoothOp n p hs (smoothOp n p ht (packP U.val h))
  rw [smooth_pack _ hp.le, smooth_pack ht hp.le, smooth_pack hs hp.le]
  exact Lp.ext ((pack_ae _ _).trans ((EventuallyEq.of_eq (congrArg (fun y : Field n =>
    (y : X → ℝ)) (join_L2 hs ht U.val))).trans (pack_ae _ _).symm))

end NonLocalLib.Application.C13.Compact
