module

public import NonLocalLib.Kernel.DelayedFlow
import Mathlib.Tactic.Positivity

/-!
# E8 · Time delay and the stationary profile

Bonforte, Sire and Vázquez, Theorems 2.3, 2.5, 2.6, PDF pp. 6–7
and §5.2, pp. 19–21. The bracket is the comparison between the power
profile and its translate. It is a hypothesis, not an estimate derived
here from a fractional Laplace equation.
-/

public section
namespace NonLocalLib.Application.E8
open MeasureTheory Real Filter Topology NonLocalLib.Kernel Delay
variable {X : Type*} {U u : ℝ → X → ℝ} {S : X → ℝ} {m d t B : ℝ}

-- claim: E8-t2-3@1
/-- Scaling invariance forces the separated profile (16). A delayed
comparison and a bounded nonnegative profile imply uniform convergence
with the shifted normalization in (14). Construction, PDE uniqueness and
the estimates giving the comparison are outside this argument. -/
theorem profile (hm : 1 < m) (hd : 0 ≤ d)
    (scale : ∀ k τ : ℝ, 0 < k → 0 < τ → ∀ x, U τ x = k * U (k^(m-1)*τ) x)
    (pos : ∀ x, 0 ≤ U 1 x) (bound : ∀ x, U 1 x ≤ B)
    (cmp : ∀ᶠ τ in atTop, bracket (m-1)⁻¹ d (U 1) u τ) :
    (∀ τ : ℝ, 0 < τ → ∀ x, U τ x = U 1 x / τ^((m-1)⁻¹)) ∧
    TendstoUniformly (fun τ x => (1+τ)^((m-1)⁻¹) * u τ x) (U 1) atTop :=
  ⟨fun _ h x => separation hm scale h x,
    uniform hd (inv_nonneg.mpr (sub_nonneg.mpr hm.le)) pos bound cmp⟩

#print axioms profile

-- claim: E8-t2-5@1
/-- From the comparison in §5.2 derive both a pointwise bound of
order 1/τ after scaling and the L¹ bound (19) in time log(1+τ).
The exact first-order coefficient for a delayed profile proves
sharpness for d > 0. No entropy inequality is assumed or checked. -/
theorem rates [MeasurableSpace X] {μ : Measure X} (hm : 1 < m) (ht : 1 ≤ t) (hd : 0 ≤ d)
    (pos : ∀ x, 0 ≤ S x) (hi : Integrable S μ) (hj : Integrable (u t) μ)
    (cmp : bracket (m-1)⁻¹ d S u t) :
    (∀ x, |t^((m-1)⁻¹) * u t x - S x| ≤ (m-1)⁻¹ * (d/t) * S x) ∧
    (∫ x, |(1+t)^((m-1)⁻¹) * u t x - S x| ∂μ) ≤
      (coefficient (m-1)⁻¹ d * (∫ x, S x ∂μ)) * exp (-log (1+t)) ∧
    Tendsto (fun τ => τ * (1-ratio (m-1)⁻¹ d τ)) atTop (𝓝 ((m-1)⁻¹*d)) := by
  have hb := inv_nonneg.mpr (sub_nonneg.mpr hm.le)
  exact ⟨fun x => absolute (zero_lt_one.trans_le ht) hd hb (pos x) (cmp x).1 (cmp x).2,
    logarithmic ht hd hb pos hi hj cmp,sharp _ hd⟩

#print axioms rates

-- claim: E8-t2-6@1
/-- Deduce the pointwise relative-error estimate (21), uniform in
space, with the stated constant and including t = d. Here d is the
delay. Require positive interior S and an available comparison at t.
Obtaining the waiting time and its dependence on data is separate. -/
theorem relativeError (hm : 1 < m) (hd : 0 < d) (ht : d ≤ t)
    (pos : ∀ x, 0 < S x) (cmp : bracket (m-1)⁻¹ d S u t) :
    ∀ x, |u t x / (S x / t^((m-1)⁻¹)) - 1| ≤ (2/(m-1)) * (d/(t+d)) := by
  intro x
  rw [div_eq_mul_inv 2]
  exact stated (hd.trans_le ht) hd.le ht (inv_nonneg.mpr (sub_nonneg.mpr hm.le))
    (pos x) (cmp x).1 (cmp x).2

#print axioms relativeError

end NonLocalLib.Application.E8
