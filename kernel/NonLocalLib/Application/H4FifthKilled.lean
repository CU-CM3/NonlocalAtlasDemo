module

public import NonLocalLib.Application.H4FifthFractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A deterministic killed transition gives the path expectation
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


namespace Stable

variable (H : Stable P U β)
include H

theorem evaluation (hT : Action T) (e : E →L[ℝ] ℝ) (x : E) (t : ℝ) :
    e (mix P U (orbit T x) t) = ∫ ω, e (T (inverse (U ω) t) x) ∂P :=
  (e.integral_comp_comm (slice_int H.clock (hT.curve x) t)).symm

theorem trace (hT : Action T) (he : ∀ r ≥ 0, e (T r x) = 0) (t : ℝ) :
    e (mix P U (orbit T x) t) = 0 := by
  rw [H.evaluation hT e]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun ω =>
    he _ ((H.clock.paths ω).inverse_nonneg t))

theorem killed_value (hT : Action T) (hx : Measurable X) (hτ : Measurable τ)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ C)
    (he : ∀ r ≥ 0, e (T r x) = heat R X τ f r) (t : ℝ) :
    e (mix P U (orbit T x) t) =
      ∫ p : Ξ × Ω, killed X τ f (p.1,inverse (U p.2) t) ∂R.prod P := by
  have hi := mix_integral R P (killed_measurable hx hτ hf) (H.meas t) (killed_bound hb)
  rw [H.evaluation hT e,hi]
  change _ = ∫ s, heat R X τ f s ∂P.map (fun ω => inverse (U ω) t)
  rw [integral_map (H.meas t).aemeasurable (heat_measurable R hx hτ hf).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    he _ ((H.clock.paths ω).inverse_nonneg t))

-- claim: H4-t3-1@1
/-- Starting with the deterministic killed semigroup, the integral
Caputo problem has a unique generator-domain solution in the specified
class, and evaluation gives the stopped random-time payoff of (3.1).
Spatial classical regularity requires a separate identification. -/
theorem killed_fractional (hT : Action T) (hg : graph T x y)
    (hx : Measurable X) (hτ : Measurable τ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ C)
    (he : ∀ r ≥ 0, e (T r x) = heat R X τ f r) :
    let u := mix P U (orbit T x)
    let d := slope P U β (orbit T y)
    u 0 = x ∧
      (∀ t > 0, HasDerivAt u (d t) t ∧
        IntervalIntegrable (fun r => kernel β r • d (t-r)) volume 0 t ∧
        graph T (u t) (conv (kernel β) d t)) ∧
      (∀ t, e (u t) = ∫ p : Ξ × Ω, killed X τ f (p.1,inverse (U p.2) t) ∂R.prod P) ∧
      (∀ w g, Curve w → (∀ t ≤ 0, w t = x) → Good g →
        (∀ t > 0, HasDerivAt w (g t) t) →
        (∀ t > 0, graph T (w t) (conv (kernel β) g t)) → w = u) := by
  have h := H.fractional hT hg
  refine ⟨h.2.2.1,?_,H.killed_value hT hx hτ hf hb he,?_⟩
  · intro t ht
    obtain ⟨hd,_,hi,hc,hs⟩ := h.2.2.2.2 t ht
    exact ⟨hd,hi,hc.symm ▸ hs⟩
  intro w g hw hz hi hd hs
  have hc := caputo_symbol hw hi hd H.order.2
  rw [hz _ le_rfl] at hc
  exact Evolution.unique ⟨hw,hz,good_conv (kernel_good H.order.2) hi,hs,hc⟩ H hT

#print axioms killed_fractional

end Stable

end NonLocalLib.Application.H4.Fifth
