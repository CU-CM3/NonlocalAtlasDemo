module

public import NonLocalLib.Application.C13CompactHead
public import NonLocalLib.Application.C13CompactCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bessel potential sends weak convergence to strong local Lᵖ convergence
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

variable [Fact (1 ≤ ENNReal.ofReal p)]

open C10.Average
variable {D S : Set (Space n)} {ν : Measure (Space n)} {B : ℝ}
  {w : ℕ → LpR n p}

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem restrict_sum (hS : MeasurableSet S) (hp : 1 ≤ p)
    (hu : InP p u) (hv : InP p v) (he : f =ᵐ[volume] u+v) :
    size p (S.indicator f) ≤ size p (S.indicator u) + size p v := by
  have h : S.indicator f =ᵐ[volume] S.indicator u + S.indicator v := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ S <;> simp [h,hx]
  rw [size_congr _ h]
  exact (C9.Morrey.norm_add hp (hu.indicator hS.nullMeasurableSet)
    (hv.indicator hS.nullMeasurableSet)).trans
      (add_le_add le_rfl (restrict_bound hv hS))

theorem local_limit (hs : 0 < s) (hp : 1 < p) (hw : WeakLimit w 0)
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) :
    Tendsto (fun i => size p (S.indicator (smoothOp n p hs (w i)))) atTop (𝓝 0) := by
  have := probG n hs
  apply tendsto_order.2
  refine ⟨fun b hb => Eventually.of_forall fun i => hb.trans_le (size_nn _ _),?_⟩
  intro ε hε
  obtain ⟨m,h⟩ := tail_cost hs hp hw (half_pos hε)
  filter_upwards [(head_limit hs hp hw hS hfin m).eventually (gt_mem_nhds (half_pos hε))]
    with i hi
  have hd := zone_meas n s m
  refine lt_of_le_of_lt (restrict_sum hS hp.le
    (part_mem (ν:=lawG n s) hd hp (Lp.memLp (w i))).1
    (part_mem (ν:=lawG n s) hd.compl hp (Lp.memLp (w i))).1 (sum_part hs hd (w i))) ?_
  exact (add_lt_add hi (h i)).trans_eq (add_halves ε)

end NonLocalLib.Application.C13.Compact
