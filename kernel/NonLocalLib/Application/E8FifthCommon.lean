module

public import NonLocalLib.Application.E8FifthScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Synchronizing the almost-everywhere statements in time

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Comparison at countably many time pairs and continuity of the
scalar time paths give a common set of full measure. Its null
complement is mapped to a single regular point for intermediate
pointwise calculations.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℝ} {W V : ℝ → X → ℝ}

variable {E : Energy μ H}

theorem rational_near {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 x, p t) : ∃ q : ℚ, p q := by
  obtain ⟨s,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨x,hx⟩
  exact ⟨q,hs hq⟩

theorem rational_order {F : ℝ → ℝ} (h : ContinuousOn F (Ioi 0))
    (hr : ∀ q r : ℚ, 0 < (q:ℝ) → (q:ℝ) ≤ r → F q ≤ F r) :
    ∀ a b, 0 < a → a ≤ b → F a ≤ F b := by
  intro a b ha hb
  rcases hb.eq_or_lt with he|he
  · rw [he]
  by_contra! hf
  obtain ⟨c,hc,hc'⟩ := exists_between he
  obtain ⟨d,hd,hd'⟩ := exists_between hf
  have h₁ := h.continuousAt (Ioi_mem_nhds ha)
  have h₂ := h.continuousAt (Ioi_mem_nhds (ha.trans he))
  obtain ⟨q,hq,hq',hx⟩ := rational_near ((lt_mem_nhds ha).and
    ((gt_mem_nhds hc).and (h₁.eventually (lt_mem_nhds hd'))))
  obtain ⟨r,hr',hy⟩ := rational_near ((lt_mem_nhds hc').and (h₂.eventually (gt_mem_nhds hd)))
  exact (not_le.mpr (hy.trans hx)) (hr q r hq (hq'.trans hr').le)

theorem Strong.common [IsFiniteMeasure μ] (hu : Strong E G m u) (hm : 1 < m) :
    ∀ᵐ x ∂μ, RegularAt μ G m u x ∧ ∀ a b, 0 < a → a ≤ b →
      v m u a x ≤ v m u b x := by
  have h : ∀ᵐ x ∂μ, ∀ q r : ℚ, 0 < (q:ℝ) → (q:ℝ) ≤ r →
      v m u q x ≤ v m u r x := by
    refine ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun r => ?_))
    by_cases hq : 0 < (q:ℝ) ∧ (q:ℝ) ≤ r
    · exact (hu.ae_order hm hq.1 hq.2).mono (fun _ hx _ _ => hx)
    exact Eventually.of_forall (fun _ ha hb => (hq ⟨ha,hb⟩).elim)
  filter_upwards [hu.good,h] with x hx ho
  refine ⟨hx,rational_order (F:=fun t => v m u t x) ?_ ho⟩
  exact (continuousOn_id.rpow_const (fun _ _ => Or.inr (exponent_pos hm).le)).mul hx.cont

structure Replacement (μ : Measure X) where
  p : X → X
  meas : Measurable p
  same : p =ᵐ[μ] id

theorem Strong.choose [IsFiniteMeasure μ] (hu : Strong E G m u) (hm : 1 < m)
    (ha : Active μ u) : ∃ R : Replacement μ, ∀ x, RegularAt μ G m u (R.p x) ∧
      ∀ a b, 0 < a → a ≤ b → v m u a (R.p x) ≤ v m u b (R.p x) := by
  classical
  let p := fun x => RegularAt μ G m u x ∧ ∀ a b, 0 < a → a ≤ b →
    v m u a x ≤ v m u b x
  have hp : ∀ᵐ x ∂μ, p x := hu.common hm
  have hz : μ ≠ 0 := by
    obtain ⟨t,_,h⟩ := ha
    intro he
    rw [he] at h
    simp at h
  let := ae_neBot.mpr hz
  obtain ⟨y,hy⟩ := hp.exists
  let N := toMeasurable μ {x | ¬p x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN₀ : μ N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hp)
  let P := fun x => if x ∈ N then y else x
  have he : P =ᵐ[μ] id := by
    have hh : ∀ᵐ x ∂μ, x ∉ N := by
      rw [ae_iff]
      simpa using hN₀
    filter_upwards [hh] with x hx
    exact ite_eq_right hx
  refine ⟨⟨P,Measurable.ite hN measurable_const measurable_id,he⟩,?_⟩
  intro x
  change p (P x)
  unfold P
  split
  · exact hy
  next hx =>
    by_contra h
    exact hx (subset_toMeasurable μ {x | ¬p x} h)

#print axioms Strong.choose

end NonLocalLib.Application.E8Fifth
