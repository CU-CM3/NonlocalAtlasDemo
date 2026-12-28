module

public import NonLocalLib.Application.H3FifthMaximal
public import NonLocalLib.Application.H3FifthUniformTails

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Compact containment of entire spatial trajectories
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

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω] in
theorem at_index (B : ℝ → E ≃L[ℝ] E) (Y : ℕ → Ω → E)
    (hr : 0 < r) (k : ℕ) (ω : Ω) :
    scaled B Y r ω (k/r) = B r (walk Y k ω) := by
  rw [scaled,max_eq_left (by positivity),mul_div_cancel₀ _ hr.ne',Nat.floor_natCast]

-- claim: H3-t4-1@1
/-- Journal p. 630. In the proper state space the entire spatial
path stays inside one compact ball with arbitrarily high probability
on each bounded time horizon. The first-exit estimate places the
existential quantifier inside the probability. -/
theorem compact_containment [ProperSpace E] [Fintype I] [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t))
    (hu : Tendsto u atTop atTop) (hη : 0 < η) {T : ℝ} (ht : 0 ≤ T) :
    ∃ D : Set E, IsCompact D ∧ ∀ᶠ n : ℕ in atTop,
      P {ω | ∃ t ∈ Icc (0:ℝ) T, scaled B Y (u n) ω t ∉ D} < η := by
  obtain ⟨γ,hγ,hγ'⟩ := finite_threshold Bool hη
  have h₁ : γ+γ < η := by simpa [two_mul] using hγ'
  obtain ⟨C,_,hh⟩ := uniform_tails hm hi hd hs hc ha hu hγ T
  refine ⟨Metric.closedBall 0 (2*C),isCompact_closedBall _ _,?_⟩
  filter_upwards [hh,hu.eventually (eventually_gt_atTop 0)] with n hn hr
  have hb (k : ℕ) (hk : k ≤ ⌊u n*T⌋₊) :
      P {ω | C < ‖B (u n) (walk Y k ω)‖} ≤ γ := by
    have hp : (k:ℝ)/u n ∈ Icc (0:ℝ) T :=
      ⟨by positivity,(div_le_iff₀' hr).mpr ((Nat.cast_le.mpr hk).trans
        (Nat.floor_le (mul_nonneg hr.le ht)))⟩
    have hh' := hn _ hp
    simp only [at_index B Y hr] at hh'
    exact hh'.le
  refine (measure_mono ?_).trans_lt ((maximal hm hi hd (B (u n)) hb).trans_lt h₁)
  rintro ω ⟨t,ht',hx⟩
  refine ⟨⌊u n*t⌋₊,Nat.floor_mono (mul_le_mul_of_nonneg_left ht'.2 hr.le),?_⟩
  simpa only [Metric.mem_closedBall,dist_zero_right,not_le,scaled,max_eq_left ht'.1] using hx

#print axioms compact_containment

end Stopping

end NonLocalLib.Application.H3Fifth
