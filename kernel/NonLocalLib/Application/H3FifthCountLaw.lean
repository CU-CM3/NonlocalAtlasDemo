module

public import NonLocalLib.Application.H3FifthCount
public import NonLocalLib.Application.H3FifthOrthantCriterion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Joint law convergence from the shifted clock process
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock
namespace Renewal
variable [Fintype I] {z a : I → ℝ} {Y : ℝ → Ω → I → ℝ} {D : W → I → ℝ}
variable {T : Ω → ℕ → ℝ} {N : Ω → ℝ → ℕ} {U : W → ℝ → ℝ} {q b : ℝ → ℝ}


open NonLocalLib.Application.H3 (clockVector measurable_clockVector)

-- claim: H3-t3-2@1
/-- Journal p. 629, (3.7) through the last displayed convergence.
A shifted forward-sum law as in (2.7) suffices for the actual joint
distributional convergence of completed waits under (3.6), in any finite
family of nonnegative times. Atomlessness is used only for positive
arguments of the subordinator. -/
theorem joint_count_limit (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (count : ∀ ω t, 0 ≤ t → ∀ n, n ≤ N ω t ↔ T ω n ≤ t)
    (hm : ∀ t, Measurable (fun ω => N ω t))
    (hp : ∀ w, Path (U w)) (hu : ∀ t ≥ 0, Measurable (fun w => U w t))
    (hq : ∀ᶠ c in atTop, 0 < q c) (hb : ∀ᶠ c in atTop, 0 < b (q c))
    (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1))
    (law : ∀ a : I → ℝ, (∀ i, 0 < a i) →
      TendstoInDistribution (shiftedSum b q T a) atTop (fun w i => U w (a i)) (fun _ => P) Q)
    (hae : ∀ r > 0, ∀ t, ∀ᵐ w ∂Q, U w r ≠ t) :
    TendstoInDistribution (scaledCount q N z) atTop (clockVector U z) (fun _ => P) Q := by
  have hn (c : ℝ) : Measurable (scaledCount q N z c) :=
    Measurable.of_eval fun i => (measurable_of_countable (fun n : ℕ => (n : ℝ)/q c)).comp (hm (c*z i))
  have he := measurable_clockVector hp hu z
  refine ⟨fun c => (hn c).aemeasurable,he.aemeasurable,?_⟩
  apply orthant_criterion
  intro a ha
  change Tendsto (fun c => P.map (scaledCount q N z c) (Iic a)) atTop
    (𝓝 (Q.map (clockVector U z) (Iic a)))
  simp_rw [Measure.map_apply he measurableSet_Iic,Measure.map_apply (hn _) measurableSet_Iic]
  by_cases h : ∀ i, 0 < a i
  · exact count_rect_limit h hz count hp hq hb hk (law _ h)
      (fun i => hae _ (h i) (z i))
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hneg : a i < 0 := lt_of_le_of_ne hi (ha i)
  have hx : clockVector U z ⁻¹' Iic a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    exact hneg.not_ge (((hp w).inverse_nonneg _).trans (hw i))
  rw [hx]
  apply tendsto_const_nhds.congr'
  filter_upwards [hq] with c hc
  have hy : scaledCount q N z c ⁻¹' Iic a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro ω hω
    exact hneg.not_ge ((div_nonneg (Nat.cast_nonneg _) hc.le).trans (hω i))
  rw [hy,measure_empty,measure_empty]

#print axioms joint_count_limit

end Renewal

end NonLocalLib.Application.H3Fifth
