module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# G1 · Signed second-order noise of Gaussian filters

Buades, Coll and Morel, PDF pp. 6–7. Use coordinates scaled to
unit bandwidth. For a kernel μ the removed component is the negative
of the averaged increment. The bandwidth sequence is arbitrary.
-/

public section
namespace NonLocalLib.Application.G1Expansion
open Filter Topology MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : ℕ → ℝ} {D R : ℕ → X → ℝ} {L B : X → ℝ}

/-- D is the image increment, L the linear part, Q the quadratic
part and R the quadratic-normalized remainder. -/
structure Expansion (μ : Measure X) (h : ℕ → ℝ) (D R : ℕ → X → ℝ)
    (L Q B : X → ℝ) : Prop where
  nonzero : ∀ n, h n ≠ 0
  small : Tendsto h atTop (𝓝 0)
  first : Integrable L μ
  centered : (∫ x, L x ∂μ) = 0
  identity : ∀ n, ∀ᵐ x ∂μ, D n x = h n * L x + h n ^ 2 * (Q x + R n x)
  finite : ∀ n, Integrable (R n) μ
  limit : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 0)
  majorant : Integrable B μ
  bound : ∀ n, ∀ᵐ x ∂μ, ‖R n x‖ ≤ B x

theorem expansion_limit {Q : X → ℝ}
    (e : Expansion μ h D R L Q B) (hq : Integrable Q μ) :
    Tendsto (fun n => -(∫ x, D n x ∂μ) / h n ^ 2) atTop (𝓝 (-(∫ x, Q x ∂μ))) := by
  have hz : Tendsto (fun n => ∫ x, R n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence B
      (fun n => (e.finite n).aestronglyMeasurable) e.majorant e.bound e.limit
  rw [integral_zero] at hz
  have hl := (hz.const_add (∫ x, Q x ∂μ)).neg
  rw [add_zero] at hl
  apply hl.congr
  intro n
  have hr : Integrable (fun x => Q x + R n x) μ := hq.add (e.finite n)
  rw [integral_congr_ae (e.identity n),
    integral_add (e.first.const_mul _) (hr.const_mul _),
    integral_const_mul, integral_const_mul, e.centered, mul_zero, zero_add,
    integral_add hq (e.finite n)]
  have hn := e.nonzero n
  field_simp

-- claim: G1-t2-1@1
/-- Theorem 2.1 along any bandwidth sequence. Take A, M, C as the
two pure and the mixed quadratic coordinate products. With centered
linear term and Gaussian second moments 2, 0, 2, the normalized
method noise tends to minus the Laplacian. The projected moment
identities and dominated Taylor remainder are inputs. -/
theorem planar {A M C : X → ℝ} (a b c : ℝ)
    (ea : Integrable A μ) (em : Integrable M μ) (ec : Integrable C μ)
    (ha : (∫ x, A x ∂μ) = 2) (hm : (∫ x, M x ∂μ) = 0) (hc : (∫ x, C x ∂μ) = 2)
    (e : Expansion μ h D R L (fun x => (a/2)*A x + b*M x + (c/2)*C x) B) :
    Tendsto (fun n => -(∫ x, D n x ∂μ) / h n ^ 2) atTop (𝓝 (-(a+c))) := by
  have hi : Integrable (fun x => (a/2)*A x + b*M x) μ := (ea.const_mul (a/2)).add (em.const_mul b)
  have z := expansion_limit e (hi.add (ec.const_mul (c/2)))
  rw [integral_add hi (ec.const_mul _), integral_add (ea.const_mul _) (em.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, ha, hm, hc] at z
  convert z using 2
  ring

#print axioms planar

-- claim: G1-t2-3@1
/-- Theorem 2.3 along a fixed tangent. The Hessian entries are a,b,c,
the gradient is (p,q) and d is its nonzero length. The unit-variance
tangential second moment and dominated Taylor expansion are inputs.
The limit identifies the signed half-curvature term using the printed
curvature convention. -/
theorem tangent {Z : X → ℝ} (a b c p q d : ℝ) (hd : 0 < d)
    (hz : Integrable Z μ) (h₂ : (∫ x, Z x ∂μ) = 1)
    (e : Expansion μ h D R L (fun x =>
      ((a*(-q/d)^2 + 2*b*(-q/d)*(p/d) + c*(p/d)^2)/2) * Z x) B) :
    Tendsto (fun n => -(∫ x, D n x ∂μ) / h n ^ 2) atTop
      (𝓝 (-(d/2) * ((a*q^2 - 2*b*p*q + c*p^2) / d^3))) := by
  have z := expansion_limit e (hz.const_mul _)
  rw [integral_const_mul, h₂] at z
  convert z using 2
  field_simp
  ring

#print axioms tangent

end NonLocalLib.Application.G1Expansion
