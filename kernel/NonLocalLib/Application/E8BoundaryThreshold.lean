module

public import NonLocalLib.Application.E8BoundaryGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Theorem 7.2 on density and strict inclusion

The Gagliardo representation on the whole space is used before taking the infimum over extensions. The critical case follows from finite averages of boundary corrections. The converse is a direct estimate for the quotient norm.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

-- claim: E8-t7-2@1
/-- E8, Theorem 7.2, published 2015, PDF p. 31. On a bounded nonempty
open set with locally Lipschitz graph boundary, interior smooth tests
are dense in the restriction H^s space precisely through order 1/2.
At larger orders the restriction of the constant 1 lies outside the
closure. Equality of restrictions is understood almost everywhere. -/
theorem density_threshold [NeZero n] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : Ω.Nonempty) (hg : LocalGraphs (frontier Ω)) (hs : 0 < s) (hl : s < 1) :
    (DenseTests s Ω ↔ s ≤ 1/2) ∧
    (s ≤ 1/2 → Hzero s Ω = H s Ω) ∧
    (1/2 < s → Hzero s Ω ⊂ H s Ω) := by
  have ha := fun h => density_le_half hs h ho hb hn hg
  refine ⟨⟨?_,ha⟩,fun h => dense_iff.mp (ha h),fun h => strict_inclusion ho hb hn h hl⟩
  intro hd
  by_contra! h
  exact not_approx ho hb hn h (hd _ (constant_domain hs hl ho hb hn))

#print axioms density_threshold

end NonLocalLib.Application.E8.Boundary
