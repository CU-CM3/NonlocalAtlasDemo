module

public import NonLocalLib.Application.H4FifthInteriorInterval
public import NonLocalLib.Application.H4FifthIntervalFourth
public import NonLocalLib.Application.H4FifthInteriorFourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Uniqueness for the fourth-order interval problem with only interior time derivatives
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
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {φ : ℕ → C(Icc a b,ℝ)}
    {ν : Measure (Icc a b)} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)}
    {g y : C(Icc a b,ℝ)}
variable {Ξ : Type*} [MeasurableSpace Ξ]
    {R : Measure Ξ} [IsProbabilityMeasure R]
    {X : Ξ × ℝ → Icc a b} {τ : Ξ → ℝ}
    {u d : ℝ × Icc a b → ℝ}

open ProbabilityTheory

namespace Spectrum

variable {s : Spectrum a b ρ μ φ}

-- claim: H4-t4-1@1
/-- In (4.1) for an interval the boundary traces are those of
u and Δu. The second Laplacian need not extend to the endpoints.
The proof also gives this for a variable divergence coefficient. -/
theorem fourth_identification (reg : Regular s B g y) (H : Stable P U (1/2))
    (q : Interior ν (1/2) u d) (hz : ∀ z, u (0,z) = g z)
    (he : ∀ r, 0 < r → ∃ x v : C(Icc a b,ℝ), (∀ z, x z = u (r,z)) ∧
      Profile a b s.strict ρ x v ∧
      InteriorProfile a b s.strict ρ v (fun z => d (r,z)-(1/√(π*r))*y z))
    (ht : 0 < t) (z : Icc a b) : u (t,z) = reg.input.data.solution P U (t,z) := by
  let : ν.IsOpenPosMeasure := reg.measure.symm ▸ domain_support s.strict
  refine reg.input.interior_fourth H q hz ?_ ht z
  intro n r hr
  obtain ⟨x,v,hx,hp,hv⟩ := he r hr
  have hd := q.product_deriv (φ n) hr
  have hy : Integrable (fun z => (1/√(π*r)) * (φ n z * y z)) ν :=
    (continuous_const.mul ((φ n).continuous.mul y.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : (fun z => φ n z * (d (r,z)-(1/√(π*r))*y z)) =
      (fun z => φ n z * d (r,z) - (1/√(π*r))*(φ n z*y z)) := by
    funext z
    ring
  have hw : Integrable (fun z => φ n z * (d (r,z)-(1/√(π*r))*y z)) (domain s.strict) := by
    rw [heq,← reg.measure]
    exact hd.sub hy
  have hh := s.test hp n
  have hi := s.test_interior hv n hw
  rw [← reg.measure] at hh hi
  simp_rw [hx] at hh
  rw [heq,integral_sub hd hy,integral_const_mul,hh] at hi
  linarith

-- claim: H4-t4-4@1
/-- Every fourth-order interval competitor equals both stopped
expectations. Only the first two spatial traces are imposed. -/
theorem fourth_expectation (reg : Regular s B g y) (H : Stable P U (1/2))
    (q : Interior ν (1/2) u d) (hz : ∀ z, u (0,z) = g z)
    (he : ∀ r, 0 < r → ∃ x v : C(Icc a b,ℝ), (∀ z, x z = u (r,z)) ∧
      Profile a b s.strict ρ x v ∧
      InteriorProfile a b s.strict ρ v (fun z => d (r,z)-(1/√(π*r))*y z))
    (ht : 0 < t) (z : Icc a b)
    (hk : Input.Kernel ν μ φ g R X τ z) (hx : Measurable X) (hτ : Measurable τ)
    {W : Type*} [MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
    {Y : W → ℝ} (hm : Measurable Y) (hy : Q.map Y = gaussianReal 0 (2*t).toNNReal) :
    u (t,z) = (∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P) ∧
    u (t,z) = (∫ p : Ξ × W, killed X τ g (p.1,|Y p.2|) ∂R.prod Q) := by
  have hi := (fourth_identification reg H q hz he ht z).trans
    (reg.input.from_kernel H hk hx hτ ht)
  exact ⟨hi,hi.trans (H.stopped_clocks hx hτ g.continuous.measurable
    (fun x => g.norm_coe_le_norm x) ht hm hy)⟩

#print axioms fourth_identification
#print axioms fourth_expectation

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
