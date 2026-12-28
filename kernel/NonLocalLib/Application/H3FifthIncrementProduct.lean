module

public import NonLocalLib.Application.H3FifthIncrementLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Spatial characteristic semigroups from stationary independent increments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

open Function
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {k : E →+ ℝ} {μ : Measure E}
    {p : ℝ → E → ℝ}

omit [BorelSpace E] [SecondCountableTopology E] in
theorem Increments.initial (h : Increments P A) (k : E →+ ℝ) :
    fourierTime P A k 0 = 1 := by
  rw [fourierTime,max_self]
  calc
    _ = ∫ _ : Ω, (1:ℂ) ∂P := by
      apply integral_congr_ae
      filter_upwards [h.start] with ω hω
      rw [hω,wave_zero]
    _ = 1 := by simp

omit [IsProbabilityMeasure P] in
theorem Increments.multiply (h : Increments P A) (hk : Continuous k) (ht : 0 < t)
    (hr : 0 < r) :
    fourierTime P A k (t+r) = fourierTime P A k t * fourierTime P A k r := by
  have hφ : Measurable (wave k) := by
    have hc : Continuous (wave k) := by unfold wave; fun_prop
    exact hc.measurable
  have hm : Measurable (fun ω => A ω (t+r)-A ω t) :=
    (h.coordinates (t+r)).sub (h.coordinates t)
  have hs := h.stationary (t+r) r hr (le_add_of_nonneg_left ht.le)
  rw [add_sub_cancel_right] at hs
  have he : (∫ ω, wave k (A ω (t+r)-A ω t) ∂P) = ∫ ω, wave k (A ω r) ∂P := by
    rw [← integral_map hm.aemeasurable hφ.aestronglyMeasurable,hs,
      integral_map (h.coordinates r).aemeasurable hφ.aestronglyMeasurable]
  have hi := ((h.independent t ht r hr).comp hφ hφ).integral_mul_eq_mul_integral
    (hφ.comp (h.coordinates t)).aestronglyMeasurable (hφ.comp hm).aestronglyMeasurable
  rw [fourierTime,fourierTime,fourierTime,max_eq_left ht.le,max_eq_left hr.le,
    max_eq_left (add_pos ht hr).le,← he]
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Pi.mul_apply,comp_apply,← wave_add,add_sub_cancel]

theorem Increments.exponential (h : Increments P A) (hk : Continuous k) :
    ∃ z : ℂ, ∀ t > 0, fourierTime P A k t = Complex.exp (-z*t) := by
  apply MultiplicativeTime.exponential
  refine ⟨h.continuous_time hk,h.initial k,?_⟩
  intro t ht r hr
  rcases eq_or_lt_of_le ht with rfl|ht'
  · simp [h.initial]
  rcases eq_or_lt_of_le hr with rfl|hr'
  · simp [h.initial]
  exact h.multiply hk ht' hr'

#print axioms Increments.exponential

end Kinetic

end NonLocalLib.Application.H3Fifth
