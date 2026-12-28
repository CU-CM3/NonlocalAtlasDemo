module

public import NonLocalLib.Application.H3FifthCountVersion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The forward process theorem implies the inverse count law
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock
namespace Renewal
variable [Fintype I] {z a : I → ℝ} {Y : ℝ → Ω → I → ℝ} {D : W → I → ℝ}
variable {T : Ω → ℕ → ℝ} {N : Ω → ℝ → ℕ} {U : W → ℝ → ℝ} {q b : ℝ → ℝ}

variable {J : ℕ → Ω → ℝ} {g : ℝ → ℝ}

open NonLocalLib.Application.H3 (clockVector)

-- claim: H3-t3-2@1
/-- Journal p. 629. Starting from the forward finite-dimensional limit
(2.5), nonnegative identically distributed waits, (3.6), and the clock
path and marginal properties of Section 2, construct a measurable
renewal count equal almost surely to (2.1) and prove its actual joint
distributional convergence to the inverse process. -/
theorem Forward.renewal_limit [Nonempty I] (h : Forward I P Q b (totals J) U)
    (hm : ∀ j, Measurable (J j)) (hi : ∀ j, P.map (J j) = P.map (J 0))
    (hp : ∀ j, ∀ᵐ ω ∂P, 0 ≤ J j ω) (hq : Tendsto q atTop atTop)
    (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1)) (hc : Kinetic.ClockLaw Q U g β)
    (hz : ∀ i, 0 ≤ z i) :
    (∀ᵐ ω ∂P, ∀ t ≥ 0, IsGreatest {n | totals J ω n ≤ t} (renewals J ω t)) ∧
    TendstoInDistribution (scaledCount q (renewals J) z) atTop
      (clockVector U z) (fun _ => P) Q := by
  have hg := h.good_ae hm hp hq hk hc
  constructor
  · filter_upwards [hg] with ω hω
    intro t ht
    have he (n : ℕ) : n ≤ renewals J ω t ↔ totals J ω n ≤ t := by
      simpa only [totals,version,hω,↓reduceIte] using renewal_iff J ω t ht n
    exact ⟨(he _).mp le_rfl,fun n hn => (he n).mpr hn⟩
  apply (h.version_law hg).counts (version_measurable hm) _ hq hk hc hz
    (renewal_iff J) (renewals_measurable hm)
  intro n
  rw [Measure.map_congr (version_values hg n),Measure.map_congr (version_values hg 0),hi n]

namespace Forward
#print axioms renewal_limit
end Forward

end Renewal

end NonLocalLib.Application.H3Fifth
