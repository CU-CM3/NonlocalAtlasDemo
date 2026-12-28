module

public import NonLocalLib.Application.H3FifthPredictable

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Short-increment bounds after arbitrary discrete stopping times
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Stopping
open Spatial LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}
variable {η : ℝ≥0∞} {u : ℕ → ℝ}
variable {τ : Ω → ℕ} {k j : ℕ} {S : Set Ω}

def stoppedIncrement (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E)
    (r : ℝ) (τ l : Ω → ℕ) (ω : Ω) :=
  B r (walk Y (τ ω + l ω) ω) - B r (walk Y (τ ω) ω)

-- claim: H3-t4-1@1
/-- Journal p. 630. Strengthen the deterministic increment estimate
(4.1) to a discrete stopping-time bound, uniformly over stopping indices
and all short lengths selected using the jumps seen by that index.
This is a step toward path tightness, not the completed J1 theorem. -/
theorem stopped_tail [Fintype I] [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t))
    (hu : Tendsto u atTop atTop) (he : 0 < ε) (hη : 0 < η) :
    ∃ d > 0, ∀ᶠ n : ℕ in atTop, ∀ τ l : Ω → ℕ, Known Y τ l →
      (∀ ω, (l ω:ℝ)/u n ≤ d) →
      P {ω | ε < ‖stoppedIncrement B Y (u n) τ l ω‖} < η := by
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hη
  obtain ⟨d,hd',hh⟩ := Direct.short hm hi hd hs hc ha hu he hγ
  refine ⟨d,hd',?_⟩
  filter_upwards [hh,hu.eventually (eventually_gt_atTop 0)] with n hn hn'
  intro τ l hk hl
  let D := {x : E | ε < ‖B (u n) x‖}
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    (B (u n)).continuous.measurable.norm
  have h₁ (ω : Ω) : P (walk Y (l ω) ⁻¹' D) ≤ γ := by
    have hp : 0 ≤ (l ω:ℝ)/u n := by positivity
    have hb := hn 0 (0+(l ω:ℝ)/u n) (by simpa [abs_of_nonneg hp] using hl ω)
    rw [Direct.shifted hm hi hd B hn' le_rfl] at hb
    exact hb.le
  have h₂ := hk.probability hm hi hd hD h₁
  have hx (ω : Ω) :
      stoppedIncrement B Y (u n) τ l ω = B (u n) (intervalBlock Y (τ ω) (l ω) ω) := by
    rw [stoppedIncrement,← map_sub,walk_diff (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  simp only [hx]
  exact h₂.trans_lt hγ'

#print axioms stopped_tail

end Stopping

end NonLocalLib.Application.H3Fifth
