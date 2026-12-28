module

public import NonLocalLib.Application.H3FifthFirstStops

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A maximal inequality for iid spatial sums without moment assumptions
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

theorem maximal (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (F : E ≃L[ℝ] E)
    (hb : ∀ k ≤ m, P {ω | C < ‖F (walk Y k ω)‖} ≤ η) :
    P {ω | ∃ k ≤ m, 2*C < ‖F (walk Y k ω)‖} ≤ η+η := by
  let τ := hit Y F (2*C) m
  have ht : Stops Y τ := hit_stops Y F.continuous.measurable _ _
  have hτ (ω : Ω) : τ ω ≤ m := hit_le Y F (2*C) m ω
  let D := {x : E | C < ‖F x‖}
  have hD : MeasurableSet D := measurableSet_lt measurable_const F.continuous.measurable.norm
  have h₁ := (ht.known (fun k => m-k)).probability hm hi hd hD
    (fun ω => hb (m-τ ω) (Nat.sub_le _ _))
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add (hb m le_rfl) h₁))
  rintro ω ⟨k,hk,h⟩
  have hh : 2*C < ‖F (walk Y (τ ω) ω)‖ := hit_event hk h
  change C < ‖F (walk Y m ω)‖ ∨ C < ‖F (intervalBlock Y (τ ω) (m-τ ω) ω)‖
  rw [← walk_diff (hτ ω),map_sub,norm_sub_rev]
  by_contra! h'
  linarith [norm_le_norm_sub_add (F (walk Y (τ ω) ω)) (F (walk Y m ω))]

#print axioms maximal

end Stopping

end NonLocalLib.Application.H3Fifth
