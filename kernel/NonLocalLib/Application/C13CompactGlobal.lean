module

public import NonLocalLib.Application.C13CompactExterior
public import NonLocalLib.Application.C13CompactFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence of the differences on all of Euclidean space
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

omit [NeZero n] [Fact (1 ≤ ENNReal.ofReal p)] in
theorem supported (o : IsOpen Ω) {u : X → ℝ} {w : Graph n p}
    (hz : fixed Ω u z) (hw : fixed Ω u w) :
    Ω.indicator ((z-w).fst : X → ℝ) =ᵐ[volume] ((z-w).fst : X → ℝ) := by
  filter_upwards [diff_ext (w:=w) o hz,(ae_restrict_iff' o.measurableSet.compl).mp hw]
    with x he hf
  by_cases hx : x ∈ Ω
  · exact indicator_of_mem hx _
  rw [indicator_of_notMem hx,he hx,hf hx,sub_self]

theorem global_limit (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (o : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hz : XS s z) (hZ : ∀ i, XS s (Z i)) (h : WeakLimit Z z)
    (hf : ∀ i, fixed Ω u (Z i)) (hu : fixed Ω u z) :
    Tendsto (fun i => size p ((Z i-z).fst : X → ℝ)) atTop (𝓝 0) := by
  refine (local_graph hs hl hp hz hZ h o.measurableSet hb.measure_lt_top.ne).congr' ?_
  exact Eventually.of_forall fun i => size_congr _ (supported o (hf i) hu)

theorem stronger (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hz : XS s z) (hZ : ∀ i, XS s (Z i)) (h : WeakLimit Z z)
    (hpr : p < r) (hr : s*p < n → r ≤ starP n s p) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, InP r (Z i-z).fst ∧ size r (Z i-z).fst ≤ M := by
  let L := backward n hs hl hp
  obtain ⟨B,hB,hb⟩ := (h.diff.map L).bound
  obtain ⟨D,hD,hd⟩ := gain (n:=n) hs hl hp hpr hr
  refine ⟨D*B,by positivity,fun i => ?_⟩
  have eq : smoothOp n p hs (L (Z i-z)) = (Z i-z).fst :=
    congrArg WithLp.fst (left hs hl hp (graph_sub hs hl hp (hZ i) hz))
  rw [← eq]
  obtain ⟨hm,he⟩ := hd (L (Z i-z))
  exact ⟨hm,he.trans (mul_le_mul_of_nonneg_left (hb i) hD.le)⟩

end NonLocalLib.Application.C13.Compact
