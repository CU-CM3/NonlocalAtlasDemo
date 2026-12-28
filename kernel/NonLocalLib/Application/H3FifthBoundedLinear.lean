module

public import NonLocalLib.Application.H3FifthMovingLinear
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The normalization ratio is bounded by compactness and fullness
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace LimitWalk
open Spatial Renewal Payoff
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}

/-- Use the same partial sum at the real and integer scales. -/
def atOne (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (r : ℝ) (ω : Ω) :=
  B r (walk Y ⌊r⌋₊ ω)

def integer (B : ℝ → E ≃L[ℝ] E) (n : ℕ) := B n

def adjustment (B : ℝ → E ≃L[ℝ] E) (r : ℝ) : E →L[ℝ] E :=
  (B r).toContinuousLinearMap.comp (integer B ⌊r⌋₊).symm.toContinuousLinearMap

def Comparison (B : ℝ → E ≃L[ℝ] E) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ‖adjustment B r‖ ≤ C

omit [SecondCountableTopology E] in
theorem integer_law (h : TendstoInDistribution (atOne B Y) atTop V (fun _ => P) Q) :
    TendstoInDistribution (normalized (integer B) Y) atTop V (fun _ => P) Q := by
  have he : (fun n : ℕ => atOne B Y n) = normalized (integer B) Y := by
    funext n ω
    simp [atOne,normalized,integer]
  rw [← he]
  exact subsequence h tendsto_natCast_atTop_atTop

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem unbounded_sequence (h : ¬ Comparison B) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      (∀ n, 0 < ‖adjustment B (r n)‖) ∧
      Tendsto (fun n => ‖adjustment B (r n)‖) atTop atTop := by
  have he (n : ℕ) : ∃ x : ℝ, (n:ℝ) ≤ x ∧ (n:ℝ)+1 < ‖adjustment B x‖ := by
    by_contra! hn
    exact h ⟨n+1,by positivity,eventually_atTop.mpr ⟨n,hn⟩⟩
  choose r hr hr' using he
  refine ⟨r,tendsto_atTop_mono hr tendsto_natCast_atTop_atTop,?_,?_⟩
  · exact fun n => (show (0:ℝ) < n+1 by positivity).trans (hr' n)
  exact tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans
    (hr' n).le) tendsto_natCast_atTop_atTop

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem adjustment_action (B : ℝ → E ≃L[ℝ] E) (r : ℝ) (x : E) :
    adjustment B r (integer B ⌊r⌋₊ x) = B r x := by
  change B r ((integer B ⌊r⌋₊).symm (integer B ⌊r⌋₊ x)) = B r x
  rw [ContinuousLinearEquiv.symm_apply_apply]

#print axioms integer_law

end LimitWalk

end NonLocalLib.Application.H3Fifth
