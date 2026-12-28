module

public import NonLocalLib.Application.H3FifthContainment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A bound for the entire renewal clock from a single observation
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
namespace CompactWalk
open Stopping
open Spatial Renewal Payoff LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}
variable {u : ℕ → ℝ} {T : ℝ}

omit [MeasurableSpace G] in
theorem count_mono (J : ℕ → G → ℝ) (p : G) (hs : 0 ≤ s) (hst : s ≤ t) :
    renewals J p s ≤ renewals J p t := by
  apply (renewal_iff J p t (hs.trans hst) _).mpr
  exact ((renewal_iff J p s hs _).mp le_rfl).trans hst

theorem clock_tail [Nonempty I]
    (hw : Forward I R L b (totals J) U) (hjm : ∀ n, Measurable (J n))
    (hji : ∀ n, R.map (J n) = R.map (J 0)) (hjp : ∀ n, ∀ᵐ ω ∂R, 0 ≤ J n ω)
    (hq : Tendsto q atTop atTop) (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1))
    (hclock : Kinetic.ClockLaw L U g β) (ht : 0 ≤ T) (hu : Tendsto u atTop atTop)
    (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      R {p | C < (renewals J p (u n*T):ℝ)/q (u n)} < η := by
  let z : I → ℝ := fun _ => T
  let i : I := Classical.arbitrary I
  have h₁ := (hw.renewal_limit hjm hji hjp hq hk hclock (z := z) (fun _ => ht)).2
  have h₂ := h₁.continuous_comp (g := fun x : I → ℝ => x i) (continuous_apply i)
  obtain ⟨C,hC,h₃⟩ := marginal_tight (subsequence h₂ hu) hη
  refine ⟨C,hC,?_⟩
  intro n
  refine lt_of_le_of_lt (measure_mono ?_) (h₃ n)
  intro p hp
  exact lt_of_lt_of_le hp (le_abs_self ((renewals J p (u n*T):ℝ)/q (u n)))

def ctrw (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E) (q : ℝ → ℝ) (J : ℕ → G → ℝ)
    (c : ℝ) (p : Ω × G) (t : ℝ) := B (q c) (walk Y (renewals J p.2 (c*t)) p.1)

#print axioms clock_tail

end CompactWalk

end NonLocalLib.Application.H3Fifth
