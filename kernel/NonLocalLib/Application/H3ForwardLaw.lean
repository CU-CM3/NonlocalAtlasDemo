module

public import NonLocalLib.Application.H3Attraction
public import NonLocalLib.Application.H3FifthForwardCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Derive the forward-process finite-dimensional limit

Start with the one-time attraction statement (2.3). Each completed block has an iid sum law, with length given by the difference of two floors. The past and the next block are independent.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel IndependentLimits NonLocalLib.Application.H3Fifth
open Spatial Renewal
open PositiveTransform

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : ℕ → Ω → ℝ} {b : ℕ → ℝ} {U : W → ℝ → ℝ} {β s t : ℝ}

namespace Attracted
variable (p : Attracted P Q J b U)
include p

def normMap (b : ℕ → ℝ) (r : ℝ) := (b ⌊r⌋₊) • ContinuousLinearMap.id ℝ ℝ

theorem piece (hs : 0 ≤ s) (hst : s < t) (c : Law Q U β)
    (h : Separated Unit Q U) :
    TendstoInDistribution (fun r ω => run r (normMap b r) J ω t-run r (normMap b r) J ω s)
      atTop (fun w => U w t-U w s) (fun _ => P) Q := by
  have hl := rescale (follow p.law (amount_limit hs hst)) (p.transfer hs hst c h)
  have eq (r : ℝ) :
      (fun ω => b ⌊r⌋₊ / b (amount s t r) * waited J b (amount s t r) ω) =
      fun ω => (normMap b r) (walk J (amount s t r) ω) := by
    funext ω
    change _ = b ⌊r⌋₊ * totals J ω (amount s t r)
    by_cases h₀ : amount s t r = 0
    · simp [h₀,waited,totals]
    rw [waited,← mul_assoc,div_mul_cancel₀ _ (p.norm _ (Nat.pos_of_ne_zero h₀)).ne']
  refine IndependentLimits.same hl ?_ (c.increments _ _ hs hst).symm
  intro r
  rw [eq]
  exact (interval p.measure p.indep p.dist r (normMap b r) hs hst).symm

theorem forward (c : Law Q U β) (h : Separated Unit Q U) {I : Type*} [Fintype I]
    (hi : Separated I Q U) :
    Forward I P Q (fun r => b ⌊r⌋₊) (totals J) U := by
  intro a ha
  have z (r : ℝ) : ∀ᵐ ω ∂P, run r (normMap b r) J ω 0 = 0 := by
    simp [run,walk]
  exact vector z (c.paths.mono fun _ hw => hw.1)
    (fun r => separated p.measure p.indep r (normMap b r)) hi
    (fun s t hs hst => p.piece hs hst c h) a (fun i => (ha i).le)

#print axioms forward

end Attracted

end NonLocalLib.Application.H3.Clock
