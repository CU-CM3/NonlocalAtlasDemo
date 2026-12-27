module

public import NonLocalLib.Application.C13CompactCharts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear operations on the completed gradient graph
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

theorem graph_line (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    {z w : Graph n p} (hz : XS s z) (hw : XS s w) (t : ℝ) :
    XS s (z + t • w) := by
  obtain ⟨u,rfl⟩ := (closure_eq hs hl hp).le hz
  obtain ⟨v,rfl⟩ := (closure_eq hs hl hp).le hw
  refine (closure_eq hs hl hp).ge ⟨u+t • v,?_⟩
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · change smoothOp n p hs (u+t • v) = smoothOp n p hs u + t • smoothOp n p hs v
    rw [map_add,map_smul]
  · change (chart n hs hl hp _).snd = (chart n hs hl hp u).snd + t • (chart n hs hl hp v).snd
    rw [forward_eq,forward_eq,forward_eq,map_add,map_smul]

theorem graph_sub (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    {z w : Graph n p} (hz : XS s z) (hw : XS s w) : XS s (z-w) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using graph_line hs hl hp hz hw (-1)

end NonLocalLib.Application.C13.Compact
