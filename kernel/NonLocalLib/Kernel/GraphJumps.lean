module

public import NonLocalLib.Kernel.TimeMatching
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Positivity

/-!
# Countability of jump times

At either side of every time, both endpoints of the completed graph
tend to the same one-sided limit. Each fixed positive jump threshold
therefore gives a discrete set of times.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Function

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {p q r v u : ℝ}

theorem from_left (hx : IsCadlag x) (u : ℝ) :
    Tendsto (leftLim x) (𝓝[<] u) (𝓝 (leftLim x u)) :=
  (continuousWithinAt_leftLim_Iic (hx.tendsto_nhdsLT_leftLim u)).mono Iio_subset_Iic_self

theorem from_right (hx : IsCadlag x) (u : ℝ) :
    Tendsto (leftLim x) (𝓝[>] u) (𝓝 (x u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := Metric.tendsto_nhds.mp (hx.isRightContinuous u).tendsto _ (half_pos he)
  obtain ⟨v,hv,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  filter_upwards [Ioo_mem_nhdsGT hv] with t ht
  have h := (hx.tendsto_nhdsLT_leftLim t).dist (tendsto_const_nhds (x := x u))
  refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self he)
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact (show dist (x s) (x u) < ε/2 from hh ⟨hs.1,hs.2.trans ht.2⟩).le

def jumps (x : ℝ → E) := {u : ℝ | 0 < u ∧ leftLim x u ≠ x u}

theorem countable_jumps (hx : IsCadlag x) : (jumps x).Countable := by
  let F (n : ℕ) := {u | 1/((n:ℝ)+1) ≤ dist (leftLim x u) (x u)}
  have hf (n) : (F n).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    apply isDiscrete_iff_nhdsNE.mpr
    intro t _
    have he : 0 < 1/((n:ℝ)+1) := by positivity
    have h : Tendsto (fun s => dist (leftLim x s) (x s)) (𝓝[≠] t) (𝓝 0) := by
      rw [← nhdsLT_sup_nhdsGT,tendsto_sup]
      exact ⟨by simpa only [dist_self] using
          (from_left hx t).dist (hx.tendsto_nhdsLT_leftLim t),
        by simpa only [dist_self] using
          (from_right hx t).dist (hx.isRightContinuous t).tendsto⟩
    apply inf_principal_eq_bot.mpr
    filter_upwards [h.eventually (gt_mem_nhds he)] with s hs
    exact hs.not_ge
  apply (Set.countable_iUnion hf).mono
  rintro t ⟨_,ht⟩
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (dist_pos.mpr ht))).exists
  exact mem_iUnion.mpr ⟨n,hn.le⟩

#print axioms countable_jumps

end NonLocalLib.Kernel.Skorokhod
