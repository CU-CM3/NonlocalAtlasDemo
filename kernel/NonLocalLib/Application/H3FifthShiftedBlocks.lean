module

public import NonLocalLib.Application.H3FifthClosedTail

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Identical block laws under translated real observation times
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Direct
open Spatial LimitWalk Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}
variable {η : ℝ≥0∞} {u : ℕ → ℝ}

omit [NormedSpace ℝ E] in
theorem block_tail (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (U : E → E) (hu : Measurable U)
    (h : m ≤ n) (ε : ℝ) :
    P {ω | ε < ‖U (walk Y n ω - walk Y m ω)‖} =
    P {ω | ε < ‖U (walk Y (n-m) ω)‖} := by
  have he := independent_block hm hi hd m (n-m)
  let D := {x : E | ε < ‖U x‖}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hu.norm
  have hh := congrArg (fun μ : Measure E => μ D) he.map_eq
  rw [Measure.map_apply_of_aemeasurable he.aemeasurable_fst hD,
    Measure.map_apply_of_aemeasurable he.aemeasurable_snd hD] at hh
  simp only [walk_diff h]
  exact hh

theorem shifted (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (B : ℝ → E ≃L[ℝ] E)
    (hr : 0 < r) (ht : 0 ≤ t) (n : ℕ) (ε : ℝ) :
    P {ω | ε < dist (scaled B Y r ω (t+(n:ℝ)/r)) (scaled B Y r ω t)} =
      P {ω | ε < ‖B r (walk Y n ω)‖} := by
  have ha : 0 ≤ t + (n:ℝ)/r := by positivity
  simp only [dist_eq_norm,scaled,max_eq_left ht,max_eq_left ha,mul_add,mul_div_cancel₀ _ hr.ne',
    Nat.floor_add_natCast (mul_nonneg hr.le ht),← map_sub]
  rw [block_tail hm hi hd (B r) (B r).continuous.measurable (Nat.le_add_right _ _) ε,
    Nat.add_sub_cancel_left]

theorem blocks (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (B : ℝ → E ≃L[ℝ] E)
    (hr : 0 < r) (hs : 0 ≤ s) (hst : s ≤ t) (ε : ℝ) :
    P {ω | ε < dist (scaled B Y r ω t) (scaled B Y r ω s)} =
      P {ω | ε < ‖B r (walk Y (⌊r*t⌋₊-⌊r*s⌋₊) ω)‖} := by
  simp only [dist_eq_norm,scaled,max_eq_left hs,max_eq_left (hs.trans hst),← map_sub]
  exact block_tail hm hi hd (B r) (B r).continuous.measurable
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hst hr.le)) ε

#print axioms shifted

end Direct

end NonLocalLib.Application.H3Fifth
