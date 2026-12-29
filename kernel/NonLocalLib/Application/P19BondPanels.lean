module
public import NonLocalLib.Application.P19HorizonBound
public import NonLocalLib.Kernel.ObservationCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Whole-space comparison before chaining bonds
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel NonLocalLib.Kernel.Observation
open scoped Classical
variable {n : ℕ} {R δ t K a β : ℝ}
local notation "X" => Space n
variable {D : Set (Space n)} {u : Space n → Space n} {J f : ℝ → ℝ}
variable {μ : Measure (Space n)} [IsFiniteMeasure μ] {m : ℕ}

theorem split_fee (hz : ZeroOff D u) (hd : 0 < δ) (hf : Cohesive f) (ξ x : X) :
    fee δ f u ξ x ≤
      D.indicator (fee δ f u ξ) x + D.indicator (fee δ f u (-ξ)) (x+δ • ξ) := by
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => fee_nn hd hf _ _ _) _)
  rw [indicator_of_notMem hx,zero_add]
  by_cases hy : x+δ • ξ ∈ D
  · rw [indicator_of_mem hy]
    change f (axialSq δ u ξ x / _) ≤ f (axialSq δ u (-ξ) (x+δ • ξ) / _)
    simp only [reverse_bond,norm_neg,le_refl]
  simp [indicator_of_notMem hy,fee,bondCost,axial,jump,hz _ hx,hz _ hy,hf.zero]

theorem whole_fee [IsFiniteMeasure (volume.restrict D)]
    (hD : MeasurableSet D) (hm : Measurable u) (hz : ZeroOff D u)
    (hd : 0 < δ) (hf : Cohesive f) (ξ : X) :
    Integrable (fee δ f u ξ) ∧ (∫ x, fee δ f u ξ x) ≤
      bodyInt D (fee δ f u) ξ + bodyInt D (fee δ f u) (-ξ) := by
  have hi := (fee_int (μ := (0 : Measure X)) (D := D) hd hf hm).1
  have h₁ := (integrable_indicator_iff hD).mpr (hi ξ)
  have h₂ := ((integrable_indicator_iff hD).mpr (hi (-ξ))).comp_add_right (δ • ξ)
  have he : Integrable (fee δ f u ξ) := by
    refine (h₁.add h₂).mono' (((fee_meas hd hf hm).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (fee_nn hd hf u ξ x)]
    exact split_fee hz hd hf ξ x
  refine ⟨he,(integral_mono he (h₁.add h₂) (split_fee hz hd hf ξ)).trans_eq ?_⟩
  simp only [Pi.add_apply,integral_add h₁ h₂]
  rw [integral_add_right_eq_self (D.indicator (fee δ f u (-ξ))),integral_indicator hD,
    integral_indicator hD]
  rfl

#print axioms split_fee
#print axioms whole_fee

end NonLocalLib.Application.P19.Horizon
