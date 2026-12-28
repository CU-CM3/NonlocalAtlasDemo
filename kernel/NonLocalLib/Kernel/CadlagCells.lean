module

public import NonLocalLib.Kernel.JumpGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-!
# Every cadlag path has fine split grids on compact windows

At each point, take a left and a right neighborhood of small
oscillation separately. A finite-window Lebesgue number places every
sufficiently short cell in such a pair of neighborhoods.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

theorem small_sides (hx : IsCadlag x) (he : 0 < ε) (u : ℝ) :
    ∃ r > 0, ∀ v ∈ Metric.ball u r, ∀ w ∈ Metric.ball u r,
      (v < u ∧ w < u ∨ u ≤ v ∧ u ≤ w) → dist (x v) (x w) ≤ ε := by
  obtain ⟨r,hr,hl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hx.tendsto_nhdsLT_leftLim u) _ (half_pos he)
  obtain ⟨s,hs,hh⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (continuousWithinAt_Ioi_iff_Ici.mp (hx.isRightContinuous u)).tendsto _ (half_pos he)
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro v hv w hw h
  rcases h with h|h
  · have hv' := hl h.1 (lt_of_lt_of_le hv (min_le_left _ _))
    have hw' := hl h.2 (lt_of_lt_of_le hw (min_le_left _ _))
    linarith [dist_triangle_right (x v) (x w) (Function.leftLim x u)]
  have hv' := hh h.1 (lt_of_lt_of_le hv (min_le_right _ _))
  have hw' := hh h.2 (lt_of_lt_of_le hw (min_le_right _ _))
  linarith [dist_triangle_right (x v) (x w) (x u)]

theorem local_split (he : 0 < ε) (hab : a < b) {u : ℝ}
    (h : ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, (v < u ∧ w < u ∨ u ≤ v ∧ u ≤ w) →
      dist (x v) (x w) ≤ ε) : Split x ε a b := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  by_cases hz : a < u ∧ u ≤ b
  · refine ⟨u,hz,?_,?_⟩
    · intro v hv
      exact h v ⟨hv.1,hv.2.le.trans hz.2⟩ _ ha (Or.inl ⟨hv.2,hz.1⟩)
    intro v hv
    exact h v ⟨hz.1.le.trans hv.1,hv.2⟩ _ hb (Or.inr ⟨hv.1,hz.2⟩)
  refine ⟨b,⟨hab,le_rfl⟩,?_,?_⟩
  · intro v hv
    apply h v ⟨hv.1,hv.2.le⟩ _ ha
    rcases le_or_gt u a with hu|hu
    · exact Or.inr ⟨hu.trans hv.1,hu⟩
    exact Or.inl ⟨hv.2.trans (lt_of_not_ge fun e => hz ⟨hu,e⟩),hu⟩
  intro v hv
  simpa only [le_antisymm hv.1 hv.2,dist_self] using he.le

theorem compact_cells (hx : IsCadlag x) (he : 0 < ε) (T : ℝ) :
    ∃ δ > 0, ∀ h ∈ Ioo (0:ℝ) δ, ∀ n, tick h n ≤ T → Cells x ε h n := by
  choose r hr hr' using small_sides hx he
  have hu : Icc 0 T ⊆ ⋃ u, Metric.ball u (r u) :=
    fun v _ => mem_iUnion.mpr ⟨v,Metric.mem_ball_self (hr v)⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun _ => Metric.isOpen_ball) hu
  refine ⟨δ,hδ,?_⟩
  intro h hh n hn i hi
  obtain ⟨u,hh'⟩ := hd (tick h i) ⟨tick_nn hh.1 _,((tick_mono hh.1) hi).le.trans hn⟩
  have hm : Icc (tick h i) (tick h (i+1)) ⊆ Metric.ball u (r u) := by
    rintro v ⟨hv,hv'⟩
    apply hh'
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv)]
    rw [tick_succ] at hv'
    linarith [hh.2]
  exact local_split he (tick_mono hh.1 (Nat.lt_succ_self i)) fun v hv w hw =>
    hr' u v (hm hv) w (hm hw)

#print axioms compact_cells

end NonLocalLib.Kernel.Skorokhod
