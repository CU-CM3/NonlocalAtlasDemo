module

public import NonLocalLib.Application.C13CompactSupremum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C13 · Compactness with fixed exterior values

The proof applies to any common exterior data, hence also to data in Hˢᵖ.
All convergence norms concern the differences on the entire space, as is
needed on an unbounded exterior when the data need not belong to Lᵠ for q < p.
The sign change between C9 and C13 in the gradient coordinate is an isometry.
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

-- claim: C13-t2-3@1
/-- Bellido, Cueto and Mora-Corral (2020), Theorem 2.3, pp. 959–960.
The completed gradient graph realizes Hˢᵖ as on p. 959, Proposition 2.1(a).
Weak convergence is tested against all continuous linear functionals on
the ambient product. The allowed finite range is cut off at np/(n-sp)
only in the subcritical case. The ∞ endpoint holds when sp > n. -/
theorem compactness (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (o : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hz : XS s z) (hZ : ∀ i, XS s (Z i))
    (h : WeakLimit Z z) (hf : ∀ i, fixed Ω u (Z i)) :
    fixed Ω u z ∧
    (∀ q : ℝ, 1 ≤ q → (s*p < n → q < starP n s p) →
      Vanishes (ENNReal.ofReal q) (fun i x => (Z i).fst x - z.fst x)) ∧
    ((n:ℝ) < s*p → Vanishes ⊤ (fun i x => (Z i).fst x - z.fst x)) := by
  have hu := outside hs hl hp o hz hZ h hf
  exact ⟨hu,fun _ hq hsub => differences (finite hs hl hp o hb hz hZ h hf hu hq hsub),
    fun hg => differences (endpoint hs hl hp o hb hz hZ h hf hu hg)⟩

#print axioms compactness

end NonLocalLib.Application.C13.Compact
