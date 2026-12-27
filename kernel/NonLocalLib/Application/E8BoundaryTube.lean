module

public import NonLocalLib.Application.E8BoundaryPacking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite chart cover and nullity of the boundary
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

theorem LocalGraphs.thin (hg : LocalGraphs S) (hc : IsCompact S) : ∃ K, Thin S K := by
  have ha (a : S) : ∃ U : Set X, IsOpen U ∧ a.val ∈ U ∧ ∃ k, Thin (S ∩ U) k := by
    obtain ⟨U,v,L,ho,hm,hp⟩ := hg a.val a.property
    exact ⟨U,ho,hm,hp.thin (hc.isBounded.subset inter_subset_left)⟩
  choose U ho hm ha' using ha
  choose k hk using ha'
  obtain ⟨I,hi⟩ := hc.elim_finite_subcover U ho fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩
  refine ⟨∑ i ∈ I, k i,Finset.sum_nonneg fun i _ => (hk i).1,?_⟩
  intro δ hd he
  let T := fun i => thickening δ (S ∩ U i)
  have ht : thickening δ S ⊆ ⋃ i ∈ I, T i := by
    intro x hx
    obtain ⟨y,hy,hd'⟩ := mem_thickening_iff.mp hx
    obtain ⟨i,hi',hy'⟩ := mem_iUnion₂.mp (hi hy)
    exact mem_iUnion₂.mpr ⟨i,hi',mem_thickening_iff.mpr ⟨y,⟨hy,hy'⟩,hd'⟩⟩
  have hq : ⋃ i ∈ I, T i ⊆ thickening δ S := by
    apply iUnion₂_subset
    intro i _ x hx
    obtain ⟨y,hy,hd'⟩ := mem_thickening_iff.mp hx
    exact mem_thickening_iff.mpr ⟨y,hy.1,hd'⟩
  rw [Subset.antisymm ht hq,Finset.sum_mul]
  exact (measureReal_biUnion_finset_le I T).trans (Finset.sum_le_sum fun i _ => (hk i).2 δ hd he)

theorem Thin.null (ht : Thin S K) (hc : IsCompact S) : volume S = 0 := by
  apply (measureReal_eq_zero_iff hc.measure_lt_top.ne).mp
  apply le_antisymm _ measureReal_nonneg
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, volume.real S ≤ K*δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with δ hd he
    exact (measureReal_mono (self_subset_thickening hd S) hc.isBounded.thickening.measure_lt_top.ne).trans
      (ht.2 δ hd he.le)
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_const_nhds (x := K)).mul (tendsto_id.mono_left nhdsWithin_le_nhds)) he

theorem boundary_data [NeZero n] (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) :
    IsCompact (frontier Ω) ∧ (frontier Ω).Nonempty := by
  refine ⟨hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure,?_⟩
  by_contra! h
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr h) with h|h
  · exact hn.ne_empty h
  obtain ⟨b,hb'⟩ := (isBounded_iff_subset_closedBall (0 : X)).mp hb
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ X b
  have h' := mem_closedBall.mp (hb' (show x ∈ Ω by simp [h]))
  rw [dist_zero_right] at h'
  exact hx.not_ge h'

end NonLocalLib.Application.E8.Boundary
