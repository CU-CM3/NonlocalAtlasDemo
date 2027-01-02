module

public import NonLocalLib.Kernel.SelectionLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact convergence criterion for nonzero constant states

On the nonzero part of the graph, a converging selection must be
eventually constant. Every sequence approaching zero has a subsequence
with a constant selection.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SelectionLimit

open Filter Topology Metric Set
open scoped Classical

open Function

open NonLocalLib.Kernel.AbsoluteGraph

theorem dichotomy {r s : ℝ} (hr : r ≠ 0) (hs : Supports r s) : s = 1 ∨ s = -1 := by
  rcases hr.lt_or_gt with h|h
  · exact Or.inr ((below h).mp hs)
  exact Or.inl ((above h).mp hs)

theorem criterion {I : Type*} {F : Filter I} [F.NeBot] {u q : I → ℝ}
    (h : ∀ᶠ i in F, u i ≠ 0 ∧ Supports (u i) (q i)) {s : ℝ} :
    Tendsto q F (𝓝 s) ↔ (s = 1 ∨ s = -1) ∧ ∀ᶠ i in F, q i = s := by
  have hv : ∀ᶠ i in F, q i = 1 ∨ q i = -1 :=
    h.mono fun _ hi => dichotomy hi.1 hi.2
  constructor
  · intro hl
    have hs : s = 1 ∨ s = -1 := by
      have hh : IsClosed ({1,-1} : Set ℝ) := (Set.finite_singleton _).insert _ |>.isClosed
      exact hh.mem_of_tendsto hl (by simpa [Set.mem_insert_iff] using hv)
    refine ⟨hs,?_⟩
    filter_upwards [hv,hl.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))]
      with i hi hdist
    rw [Real.dist_eq] at hdist
    rcases hs with rfl|rfl
    · exact hi.resolve_right fun he => by norm_num [he] at hdist
    exact hi.resolve_left fun he => by norm_num [he] at hdist
  exact fun h' => tendsto_const_nhds.congr' (h'.2.mono fun _ hi => hi.symm)

theorem extraction {u q : ℕ → ℝ} (h : ∀ᶠ i in atTop, u i ≠ 0 ∧ Supports (u i) (q i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ n, q (φ n) = s := by
  have hv : ∀ᶠ i in atTop, q i = 1 ∨ q i = -1 :=
    h.mono fun _ hi => dichotomy hi.1 hi.2
  rcases frequently_or_distrib.mp hv.frequently with ha|hb
  · obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop ha
    exact ⟨φ,hφ,1,Or.inl rfl,hf⟩
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop hb
  exact ⟨φ,hφ,-1,Or.inr rfl,hf⟩

theorem side_extraction {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ n, side (r (φ n)) = s := by
  apply extraction (u := state ∘ r) (q := side ∘ r)
  filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
  have he : 0 < r i := hi
  have hn : state (r i) ≠ 0 := abs_pos.mp (by rw [state_norm he]; exact he)
  exact ⟨hn,(forced he).mpr rfl⟩

end NonLocalLib.Kernel.SelectionLimit
