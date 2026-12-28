module

public import NonLocalLib.Application.H4FifthBrownian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Survival before and after the inverse time change
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}

open NonLocalLib.Kernel.RandomTime

def alive {S : Type*} (D : Set S) (X : ℝ → S) (t : ℝ) :=
  ∀ r ∈ Icc 0 t, X r ∈ D

theorem alive_inverse {S : Type*} {A : ℝ → ℝ} (ha : Path A) (D : Set S)
    (X : ℝ → S) (ht : 0 ≤ t) :
    alive D X (inverse A t) ↔ alive D (fun s => X (inverse A s)) t := by
  constructor
  · intro h s hs
    exact h _ ⟨ha.inverse_nonneg _,ha.inverse_monotone hs.2⟩
  intro h r hr
  have he : r ∈ Icc (inverse A 0) (inverse A t) := by rw [inverse_zero ha]; exact hr
  obtain ⟨s,hs,hv⟩ := intermediate_value_Icc ht (continuous_inverse ha).continuousOn he
  rw [← hv]
  exact h s hs

-- claim: H4-t3-6@1
/-- The second stopping event in (3.20). Survival of X up to E_t and
survival of the time-changed path up to t coincide, since the inverse
visits every intermediate time even when it has a flat stretch. -/
theorem stopped_path (H : Stable P U β) {Ξ S : Type*} [MeasurableSpace Ξ]
    (R : Measure Ξ) (D : Set S) (X : Ξ × ℝ → S) (τ : Ξ → ℝ) (g : S → ℝ)
    (he : ∀ᵐ w ∂R, ∀ s ≥ 0, s < τ w ↔ alive D (fun r => X (w,r)) s)
    (ht : 0 ≤ t) :
    (∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P) =
      ∫ p : Ξ × Ω, Set.indicator
        {p : Ξ × Ω | alive D (fun r => X (p.1,inverse (U p.2) r)) t}
        (fun p => g (X (p.1,inverse (U p.2) t))) p ∂R.prod P := by
  apply integral_congr_ae
  filter_upwards [(measurePreserving_fst (μ:=R) (ν:=P)).quasiMeasurePreserving.ae he] with p hp
  have hi := (hp _ ((H.clock.paths p.2).inverse_nonneg t)).trans
    (alive_inverse (H.clock.paths p.2) D (fun r => X (p.1,r)) ht)
  by_cases hs : inverse (U p.2) t < τ p.1
  · rw [indicator_of_mem (hi.mp hs),killed,ite_eq_left hs]
  rw [indicator_of_notMem (mt hi.mpr hs),killed,ite_eq_right hs]

#print axioms stopped_path

end NonLocalLib.Application.H4.Fifth
