module

public import NonLocalLib.Application.C13CompactLocal
public import NonLocalLib.Application.C13CompactLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence of restrictions in the graph norm setting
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

variable {S D : Set (Space n)} {B : ℝ} {z : Graph n p} {Z : ℕ → Graph n p}

theorem local_graph (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hz : XS s z) (hZ : ∀ i, XS s (Z i)) (h : WeakLimit Z z)
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) :
    Tendsto (fun i => size p (S.indicator ((Z i-z).fst : X → ℝ))) atTop (𝓝 0) := by
  have ht := h.diff.map (backward n hs hl hp)
  rw [map_zero] at ht
  refine (local_limit hs hp ht hS hfin).congr' (Eventually.of_forall fun i => ?_)
  have he := congrArg WithLp.fst (left hs hl hp (graph_sub hs hl hp (hZ i) hz))
  change smoothOp n p hs (backward n hs hl hp (Z i-z)) = _ at he
  rw [he]

omit [NeZero n] in
theorem zero_of_size (f : LpR n p) (hS : MeasurableSet S)
    (h : size p (S.indicator (f : X → ℝ)) = 0) :
    ∀ᵐ x ∂volume, x ∈ S → f x = 0 := by
  have hm := (Lp.memLp f).indicator hS.nullMeasurableSet
  have he := (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right hm.eLpNorm_ne_top
  have hn : ENNReal.ofReal p ≠ 0 := (one_pos.trans_le Fact.out).ne'
  have hz := (eLpNorm_eq_zero_iff hn).mp he
  filter_upwards [hz] with x hx
  intro h
  rw [indicator_of_mem h] at hx
  exact hx

end NonLocalLib.Application.C13.Compact
