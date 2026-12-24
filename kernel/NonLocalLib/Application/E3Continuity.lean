module

public import NonLocalLib.Kernel.UniformExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kuusi, Mingione and Sire, Section 6, PDF pp. 36–37

Fix a relatively compact inner subdomain X. Use M(x,t)=|μ|(B_t(x)),
q=1/(p−1), b=(sp−n)q−1. The Wolff integral is written with respect to
dt rather than dt/t, so the extra exponent −1 is part of b.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.RadialPotential

namespace NonLocalLib.Application.E3

variable {X : Type*} [TopologicalSpace X] {q b α H C : ℝ}
    {M : X → ℝ → ℝ} {E A : ℝ → X → ℝ} {u : X → ℝ}
    {B : ℝ → ℝ} {D : ℝ → ℝ → ℝ}

def powered (q : ℝ) (M : X → ℝ → ℝ) (x : X) (t : ℝ) := M x t ^ q

-- claim: E3-t1-5@1
/-- From uniform decay of the Wolff integral, deduce small normalized
mass, uniform vanishing of the excess and uniform convergence of ball
averages to a continuous representative. Assumes integrability, the
two-parameter comparison from (5.5) after bounding the tail, continuity
of the averages and the comparison from (1.28). These PDE inputs and
their validity for a solution obtained by approximation remain open. -/
theorem wolffContinuity (hq : 0 < q) (ha : 0 < α) (hc : 0 ≤ C)
    (nonneg : ∀ x t, 0 ≤ t → 0 ≤ M x t)
    (mono : ∀ x, MonotoneOn (M x) (Ioi 0))
    (finite : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x,
      IntervalIntegrable (fun t => powered q M x t * t ^ b) volume 0 r)
    (wolff : Small (potential b (powered q M)))
    (coeff : ∀ σ ∈ Ioo 0 1, ∀ δ ∈ Ioo 0 1, 0 ≤ D σ δ)
    (decay : ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, E (σ*r) x ≤
        H * σ^α + B σ * δ + D σ δ * density b (powered q M) r x)
    (avg : ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (A r))
    (cmp : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x,
      |u x - A r x| ≤ C * (E r x + potential b (powered q M) r x)) :
    Small (density b (powered q M)) ∧ Small E ∧
      TendstoUniformly A u (𝓝[>] (0 : ℝ)) ∧ Continuous u := by
  have mass := mass_small (fun x t ht => Real.rpow_nonneg (nonneg x t ht) q)
    (fun x s hs t ht hst => Real.rpow_le_rpow (nonneg x s (le_of_lt hs))
      (mono x hs ht hst) hq.le) finite wolff
  have vmo := small_excess ha coeff decay mass
  exact ⟨mass, vmo, continuous_of_average hc vmo wolff avg cmp⟩

#print axioms wolffContinuity

end NonLocalLib.Application.E3
