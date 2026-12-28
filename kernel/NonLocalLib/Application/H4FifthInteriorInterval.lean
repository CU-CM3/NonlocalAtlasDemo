module

public import NonLocalLib.Application.H4FifthInteriorSpatial
public import NonLocalLib.Application.H4FifthInteriorProduct
public import NonLocalLib.Application.H4FifthIntervalInitial
public import NonLocalLib.Application.H4FifthIntervalSolution
public import NonLocalLib.Application.H4FifthInteriorCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Identification of fractional interval solutions in the interior time growth class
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

namespace Spectrum

variable {s : Spectrum a b ρ μ φ}

-- claim: H4-t3-1@1
/-- On an interval with ρ = 1 the uniqueness step of (3.1) needs
no continuous extension of the Laplacian to the boundary. In fact,
the same proof works for positive continuous reciprocal diffusivity. -/
theorem fractional_identification (reg : Regular s B g y) (H : Stable P U β)
    (q : Interior ν β u d) (hz : ∀ z, u (0,z) = g z)
    (he : ∀ r, 0 < r → ∃ x : C(Icc a b,ℝ), (∀ z, x z = u (r,z)) ∧
      InteriorProfile a b s.strict ρ x
        (fun z => conv (kernel β) (fun w => d (w,z)) r))
    (ht : 0 < t) (z : Icc a b) : u (t,z) = reg.input.data.solution P U (t,z) := by
  let : ν.IsOpenPosMeasure := reg.measure.symm ▸ domain_support s.strict
  refine reg.input.interior_unique H q hz ?_ ht z
  intro n r hr
  obtain ⟨x,hx,hp⟩ := he r hr
  have hi := q.product_caputo H.order (φ n) hr
  rw [reg.measure] at hi
  have hh := s.test_interior hp n hi
  simp_rw [hx] at hh
  rw [reg.measure]
  exact hh

-- claim: H4-t3-6@1
/-- Every such interval competitor has the stopped inverse-time
expectation dictated by the ordinary heat kernel. -/
theorem fractional_expectation (reg : Regular s B g y) (H : Stable P U β)
    (q : Interior ν β u d) (hz : ∀ z, u (0,z) = g z)
    (he : ∀ r, 0 < r → ∃ x : C(Icc a b,ℝ), (∀ z, x z = u (r,z)) ∧
      InteriorProfile a b s.strict ρ x
        (fun z => conv (kernel β) (fun w => d (w,z)) r))
    (ht : 0 < t) (z : Icc a b)
    (hk : Input.Kernel ν μ φ g R X τ z) (hx : Measurable X) (hτ : Measurable τ) :
    u (t,z) = ∫ p : Ξ × Ω, killed X τ g (p.1,inverse (U p.2) t) ∂R.prod P :=
  (fractional_identification reg H q hz he ht z).trans (reg.input.from_kernel H hk hx hτ ht)

#print axioms fractional_identification
#print axioms fractional_expectation

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
