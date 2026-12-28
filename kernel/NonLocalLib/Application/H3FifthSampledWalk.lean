module

public import NonLocalLib.Application.H3FifthStopped

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The spatial finite-dimensional laws at the random rescaled clock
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
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}

open NonLocalLib.Application.H3 (clockVector measurable_clockVector)
open NonLocalLib.Kernel.InverseClock

/-- Equation (2.9) for every nonnegative time vector, represented by
clamping coordinates to zero before taking the observations. -/
def SpatialMarginals (I : Type*) [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure W) [IsProbabilityMeasure Q] (B : ℝ → E ≃L[ℝ] E)
    (Y : ℕ → Ω → E) (A : W → ℝ → E) :=
  ∀ d : I → ℝ, TendstoInDistribution (fun r ω => vector (scaled B Y r) ω d) atTop
    (fun w => vector (nonnegative A) w d) (fun _ => P) Q

theorem sampled_walk [CompleteSpace E] [SecondCountableTopology (E →L[ℝ] E)]
    [ProperSpace (E →L[ℝ] E)]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (h : Regular (integer B) K)
    (law : TendstoInDistribution (atOne B Y) atTop V (fun _ => P) Q)
    (hf : Full Q V) (hs : SpatialMarginals I P Q B Y A)
    (ha : ∀ w, IsCadlag (A w)) (ha' : ∀ t, Measurable (fun w => A w t))
    (hp : ∀ l, Path (U l)) (hu : ∀ t ≥ 0, Measurable (fun l => U l t))
    (hn : ∀ t, Measurable (fun g => N g t)) (hq : Tendsto q atTop atTop)
    (hc : TendstoInDistribution (scaledCount q N z) atTop (clockVector U z) (fun _ => R) L)
    {u : ℕ → ℝ} (hv : Tendsto u atTop atTop) :
    TendstoInDistribution (fun n => sample (vector (scaled B Y (q (u n))))
      (scaledCount q N z (u n))) atTop (changed A U z) (fun _ => P.prod R) (Q.prod L) := by
  have h₁ := hq.comp hv
  rw [← changed_exact A hp z]
  exact observe (vector_short hm hi hd h law hf h₁)
    (fun _ => measurable_vector (measurable_scaled hm _ _))
    (measurable_vector (measurable_limit ha ha'))
    (fun _ => scaledCount_measurable hn _) (measurable_clockVector hp hu z)
    (fun d => subsequence (hs d) h₁) (subsequence hc hv)

#print axioms sampled_walk

end LimitWalk

end NonLocalLib.Application.H3Fifth
