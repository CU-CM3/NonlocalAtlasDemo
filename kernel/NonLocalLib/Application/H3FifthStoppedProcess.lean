module

public import NonLocalLib.Application.H3FifthShiftTime
public import NonLocalLib.Application.H3FifthStoppedTail

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The stopping-time increment criterion on the real time axis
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
variable {T : Set Ω} {σ : Ω → ℝ} {h : ℝ}

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E]
    [MeasurableSpace Ω] in
theorem Time.size (ht : Time Y r σ) (hd : 0 < d) (hr : 2/d ≤ r)
    (hh : h ∈ Icc (0:ℝ) (d/2)) (ω : Ω) : (delay r σ h ω : ℝ)/r ≤ d := by
  exact (Direct.block_size hd hr (ht.nonnegative ω)
    (le_add_of_nonneg_right hh.1) (by simpa using hh.2)).2

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω] in
theorem Time.increment (ht : Time Y r σ) (hr : 0 < r) (hh : 0 ≤ h)
    (B : ℝ → E ≃L[ℝ] E) (ω : Ω) :
    dist (scaled B Y r ω (σ ω+h)) (scaled B Y r ω (σ ω)) =
      ‖stoppedIncrement B Y r (indexAt r σ) (delay r σ h) ω‖ := by
  have h₁ := Nat.floor_mono (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hh : σ ω ≤ σ ω+h) hr.le)
  rw [dist_eq_norm,scaled,scaled,max_eq_left (ht.nonnegative ω),
    max_eq_left (add_nonneg (ht.nonnegative ω) hh),stoppedIncrement,indexAt,delay,
    Nat.add_sub_of_le h₁]

-- claim: H3-t4-1@1
/-- Journal p. 630. A real-time stopping criterion toward J1 tightness:
all finite times adapted to the observed jump history and all deterministic
short delays are allowed. This is stronger than the deterministic
increment estimate (4.1). It does not invoke a path-space theorem. -/
theorem uniform_stopping [Fintype I] [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t))
    (hu : Tendsto u atTop atTop) (he : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ σ : Ω → ℝ, Time Y (u n) σ →
      ∀ h ∈ Icc (0:ℝ) δ,
        P {ω | ε < dist (scaled B Y (u n) ω (σ ω+h)) (scaled B Y (u n) ω (σ ω))} < η := by
  obtain ⟨d,hd',hh⟩ := stopped_tail hm hi hd hs hc ha hu he hη
  refine ⟨d/2,half_pos hd',?_⟩
  filter_upwards [hh,hu.eventually (eventually_ge_atTop (2/d))] with n hn hr
  intro σ ht h hh
  have hp : 0 < u n := lt_of_lt_of_le (by positivity) hr
  simp only [ht.increment hp hh.1]
  exact hn _ _ (ht.known hp hh.1) (ht.size hd' hr hh)

#print axioms uniform_stopping

end Stopping

end NonLocalLib.Application.H3Fifth
