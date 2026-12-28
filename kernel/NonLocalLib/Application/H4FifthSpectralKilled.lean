module

public import NonLocalLib.Application.H4FifthSpectralFourth
public import NonLocalLib.Application.H4FifthBrownian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Independent stopping directly from the deterministic heat expansion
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
open Real
namespace Modes
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}
open ProbabilityTheory
open NonLocalLib.Kernel.RandomTime
variable {Ξ S W : Type*} [MeasurableSpace Ξ] [MeasurableSpace S] [MeasurableSpace W]
  {R : Measure Ξ} [IsProbabilityMeasure R] {X : Ξ × ℝ → S}
  {τ : Ξ → ℝ} {g : S → ℝ} {C : ℝ}
  {Q : Measure W} [IsProbabilityMeasure Q] {Y : W → ℝ}


namespace Data

variable (h : Data μ f) {z : D}

/-- Formula (2.5) evaluated against the deterministic datum at z. -/
def HeatExpansion (μ : ℕ → ℝ) (f : ℕ → D → ℝ) (z : D)
    (R : Measure Ξ) (X : Ξ × ℝ → S) (τ : Ξ → ℝ) (g : S → ℝ) :=
  ∀ s > 0, heat R X τ g s = ∑' n, exp (-μ n*s) * f n z

omit [MeasurableSpace S] [IsProbabilityMeasure R] in
theorem deterministic (hs : HeatExpansion μ f z R X τ g) {s : ℝ} (hr : 0 < s) :
    total (heatFlow μ h.nonneg s (h.value z)) = heat R X τ g s := by
  rw [hs s hr,← (total_series _).tsum_eq]
  exact tsum_congr (component_nonneg h.nonneg (h.value z) hr.le)

-- claim: H4-t3-6@1
/-- The spectral solution of (3.19) is the stopped payoff in (3.20),
assuming only the deterministic killed transition expansion (2.5)
for this datum at the observation point. -/
theorem stopped (H : Stable P U β) (hs : HeatExpansion μ f z R X τ g)
    (hx : Measurable X) (hτ : Measurable τ) (hg : Measurable g) (hb : ∀ y, |g y| ≤ C)
    (ht : 0 < t) :
    h.solution P U (t,z) = ∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P := by
  have hi := mix_integral R P (killed_measurable hx hτ hg) (H.meas t) (killed_bound hb)
  change total (mix P U (orbit (heatFlow μ h.nonneg) (h.value z)) t) = _
  rw [H.evaluation (action h.nonneg) total,hi]
  change _ = ∫ s, heat R X τ g s ∂P.map (fun ω => inverse (U ω) t)
  rw [integral_map (H.meas t).aemeasurable (heat_measurable R hx hτ hg).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    h.deterministic hs ((H.clock.paths ω).inverse_pos ht))

-- claim: H4-t4-4@1
/-- The series solving the spectral fourth-order equation equals
both independent stopped payoffs at each positive time. -/
theorem both_payoffs (H : Stable P U (1/2)) (hs : HeatExpansion μ f z R X τ g)
    (hx : Measurable X) (hτ : Measurable τ) (hg : Measurable g) (hb : ∀ y, |g y| ≤ C)
    (ht : 0 < t) (hm : Measurable Y) (hy : Q.map Y = gaussianReal 0 (2*t).toNNReal) :
    h.solution P U (t,z) = (∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P) ∧
    h.solution P U (t,z) = (∫ p : Ξ × W, killed X τ g (p.1,|Y p.2|) ∂R.prod Q) := by
  have hi := h.stopped H hs hx hτ hg hb ht
  exact ⟨hi,hi.trans (H.stopped_clocks hx hτ hg hb ht hm hy)⟩

#print axioms stopped
#print axioms both_payoffs

end Data
end Modes

end NonLocalLib.Application.H4.Fifth
