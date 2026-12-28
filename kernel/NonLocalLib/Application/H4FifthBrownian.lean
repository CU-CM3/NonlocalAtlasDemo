module

public import NonLocalLib.Application.H4FifthKilled
public import NonLocalLib.Application.H4FifthSquare
public import NonLocalLib.Application.H4FifthGaussianLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The fourth-order equation and the two independent clocks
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}
open NonLocalLib.Kernel.RandomTime
variable {Ξ S : Type*} [MeasurableSpace Ξ] [MeasurableSpace S]
  {R : Measure Ξ} [IsProbabilityMeasure R] {X : Ξ × ℝ → S}
  {τ : Ξ → ℝ} {f : S → ℝ} {C : ℝ} {e : E →L[ℝ] ℝ}


open ProbabilityTheory

namespace Stable

variable (H : Stable P U (1/2))
    {W : Type*} [MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q] {Y : W → ℝ}
include H

theorem stopped_clocks (hx : Measurable X) (hτ : Measurable τ)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ C) (ht : 0 < t)
    (hm : Measurable Y) (hy : Q.map Y = gaussianReal 0 (2*t).toNNReal) :
    (∫ p : Ξ × Ω, killed X τ f (p.1,inverse (U p.2) t) ∂R.prod P) =
      ∫ p : Ξ × W, killed X τ f (p.1,|Y p.2|) ∂R.prod Q := by
  have hh : P.map (fun ω => inverse (U ω) t) = Q.map (fun z => |Y z|) := by
    rw [H.folded ht,← hy,Measure.map_map (show Measurable (abs : ℝ → ℝ) from continuous_abs.measurable) hm]
    rfl
  rw [mix_integral R P (killed_measurable hx hτ hf) (H.meas t) (killed_bound hb),
    mix_integral R Q (killed_measurable hx hτ hf) (show Measurable (fun z => |Y z|) from continuous_abs.measurable.comp hm) (killed_bound hb),hh]

-- claim: H4-t4-1@1
/-- The generator equation (4.1) and the two stopped expectations
in (4.2), from the deterministic transition and Brownian marginal.
The two separate zero-boundary evaluations are propagated for all t. -/
theorem brownian (hT : Action T) (hg : graph T x y)
    (hx : Measurable X) (hτ : Measurable τ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ C)
    (he : ∀ r ≥ 0, e (T r x) = heat R X τ f r)
    (ht : 0 < t) (hm : Measurable Y) (hy : Q.map Y = gaussianReal 0 (2*t).toNNReal) :
    let u := mix P U (orbit T x)
    let v := mix P U (orbit T y)
    u 0 = x ∧ graph T (u t) (v t) ∧
      (∃ w, graph T (v t) w ∧ HasDerivAt u ((1 / Real.sqrt (Real.pi*t)) • y + w) t) ∧
      e (u t) = (∫ p : Ξ × Ω, killed X τ f (p.1,inverse (U p.2) t) ∂R.prod P) ∧
      e (u t) = (∫ p : Ξ × W, killed X τ f (p.1,|Y p.2|) ∂R.prod Q) ∧
      ∀ b : E →L[ℝ] ℝ, (∀ r ≥ 0, b (T r x) = 0) → (∀ r ≥ 0, b (T r y) = 0) →
        ∀ s, b (u s) = 0 ∧ b (v s) = 0 := by
  have h := H.fourth_order hT hg
  obtain ⟨hu,hw⟩ := h.2.2.2.2 t ht
  have hi := H.killed_value hT hx hτ hf hb he t
  exact ⟨h.2.2.1,hu,hw,hi,hi.trans (H.stopped_clocks hx hτ hf hb ht hm hy),
    fun _ hx' hy' _ => ⟨H.trace hT hx' _,H.trace hT hy' _⟩⟩

#print axioms brownian

end Stable

end NonLocalLib.Application.H4.Fifth
