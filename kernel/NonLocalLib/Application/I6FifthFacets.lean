module

public import NonLocalLib.Application.I6FifthNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite reduction of the local Lipschitz graph condition
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

def LipschitzBase (T : Board d h C N ι σ) := ∀ c ∈ frontier (body T), Nonempty (Chart T c)

structure Facets (T : Board d h C N ι σ) (α : Type*) where
  center : α → Plane d
  chart : ∀ i, Chart T (center i)
  cover : frontier (body T) ⊆ ⋃ i, ball (center i) (chart i).radius

theorem finite_charts (hL : LipschitzBase T) :
    ∃ α : Type, ∃ _ : Fintype α, Nonempty (Facets T α) := by
  classical
  let P := fun c : frontier (body T) => Classical.choice (hL c c.property)
  let U := fun c : frontier (body T) => ball (c:Plane d) (P c).radius
  have hs : frontier (body T) ⊆ ⋃ c, U c :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (P ⟨x,hx⟩).radius_pos⟩
  have hc := (compact_body T).of_isClosed_subset isClosed_frontier (compact_body T).isClosed.frontier_subset
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) hs
  refine ⟨↥I,inferInstance,⟨fun i => i.val.val,fun i => P i.val,?_⟩⟩
  intro x hx
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hI hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩

namespace Facets
variable {α : Type*} [Fintype α] (V : Facets T α)

def S (i : α) := (V.chart i).sheet

def width := (1 + ∑ i, (V.chart i).depth⁻¹)⁻¹

theorem width_pos : 0 < V.width := by
  have he : 0 ≤ ∑ i, (V.chart i).depth⁻¹ :=
    Finset.sum_nonneg fun i _ => inv_nonneg.mpr (V.chart i).depth_pos.le
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one he)

theorem width_le (i : α) : V.width ≤ (V.chart i).depth := by
  have h := Finset.single_le_sum (f := fun j => (V.chart j).depth⁻¹)
    (fun j _ => inv_nonneg.mpr (V.chart j).depth_pos.le) (Finset.mem_univ i)
  have he := h.trans (le_add_of_nonneg_left zero_le_one)
  simpa only [width,one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (V.chart i).depth_pos) he

theorem captures {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1)
    {x y : Plane d} (hx : x ∈ body T) (hy : y ∈ frontier (body T))
    (hn : dist x y < δ*V.width) : x ∈ ⋃ i, (V.S i).tube δ := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (V.cover hy)
  exact mem_iUnion.mpr ⟨i,(V.chart i).near hδ hx hy hi
    (hn.trans_le (mul_le_mul_of_nonneg_left (V.width_le i) hδ.1.le))⟩

#print axioms finite_charts
#print axioms captures

end Facets

end NonLocalLib.Application.I6.Graded.Fifth
