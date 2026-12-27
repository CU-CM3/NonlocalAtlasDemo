module

public import NonLocalLib.Application.E8BoundaryLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactly supported smooth functions are dense up to the endpoint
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

theorem density_le_half [NeZero n] (hs : 0 < s) (hl : s ≤ 1/2)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hg : LocalGraphs (frontier Ω)) : DenseTests s Ω := by
  intro u hu
  obtain ⟨f,hf,hfu⟩ := hu
  have ha : Approximable s Ω f := by
    apply approx_transfer hf
    intro ε he
    obtain ⟨k,hk⟩ := ((trim_limit hf).eventually (gt_mem_nhds he)).exists
    exact ⟨trim k f,hf.trimmed k,bounded_approx hs hl ho hb hn hg (hf.trimmed k)
      (fun _ => clip_bound k _),hk⟩
  intro ε he
  obtain ⟨φ,e,ht,hw,he',hε⟩ := ha ε he
  refine ⟨φ,e,ht,hw,he'.trans ?_,hε⟩
  filter_upwards [hfu] with x hx using congrArg (· - φ x) hx

#print axioms density_le_half

end NonLocalLib.Application.E8.Boundary
