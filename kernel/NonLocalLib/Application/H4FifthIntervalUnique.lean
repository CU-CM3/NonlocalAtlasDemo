module

public import NonLocalLib.Application.H4FifthIntervalTest
public import NonLocalLib.Application.H4FifthInteriorCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Interval uniqueness from the differential equation and its actual zero trace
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
variable {u d : ℝ × Icc a b → ℝ}

namespace Spectrum

variable (s : Spectrum a b ρ μ φ) (h : Input B φ μ g y)

-- claim: H4-t3-6@1
/-- For an interval competitor the spatial Green identity follows from
the divergence equation and the two zero endpoint values. -/
theorem identify (hν : ν = domain s.strict) (H : Stable P U β)
    (q : Interior ν β u d) (hz : ∀ z, u (0,z) = g z)
    (he : ∀ r, 0 < r → ∃ x v : C(Icc a b,ℝ), (∀ z, x z = u (r,z)) ∧
      Profile a b s.strict ρ x v ∧
      ∀ z : Icc a b, z.val ∈ Ioo a b → conv (kernel β) (fun w => d (w,z)) r = v z)
    (ht : 0 < t) (z : Icc a b) : u (t,z) = h.data.solution P U (t,z) := by
  let : ν.IsOpenPosMeasure := hν.symm ▸ domain_support s.strict
  refine h.interior_unique H q hz ?_ ht z
  intro n r hr
  obtain ⟨x,v,hx,hp,hv⟩ := he r hr
  rw [hν]
  have hh := s.test hp n
  simp_rw [hx] at hh
  refine Eq.trans (integral_congr_ae ?_) hh
  filter_upwards [domain_ae s.strict] with w hw
  exact congrArg (φ n w * ·) (hv w hw)

#print axioms identify

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
