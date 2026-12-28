module

public import NonLocalLib.Application.H4FifthIntervalTest
public import NonLocalLib.Application.H4FifthInteriorFourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Interval uniqueness from the twice-applied operator with both zero traces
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

-- claim: H4-t4-4@1
/-- Twice applying the Green formula yields fourth-order uniqueness
on the interval. The second trace is the boundary value of Lu. -/
theorem identify_fourth (hν : ν = domain s.strict) (H : Stable P U (1/2))
    (q : Interior ν (1/2) u d) (hz : ∀ z, u (0,z) = g z)
    (he : ∀ r, 0 < r → ∃ x v w : C(Icc a b,ℝ), (∀ z, x z = u (r,z)) ∧
      Profile a b s.strict ρ x v ∧ Profile a b s.strict ρ v w ∧
      ∀ z : Icc a b, z.val ∈ Ioo a b → d (r,z) = (1/√(π*r))*y z + w z)
    (ht : 0 < t) (z : Icc a b) : u (t,z) = h.data.solution P U (t,z) := by
  let : ν.IsOpenPosMeasure := hν.symm ▸ domain_support s.strict
  refine h.interior_fourth H q hz ?_ ht z
  intro n r hr
  obtain ⟨x,v,w,hx,hp,hw,hd⟩ := he r hr
  have hh := s.test hp n
  have hi := s.test hw n
  rw [← hν] at hh hi
  simp_rw [hx] at hh
  have hy : Integrable (fun z => (1/√(π*r)) * (φ n z * y z)) ν :=
    (continuous_const.mul ((φ n).continuous.mul y.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw' : Integrable (fun z => φ n z * w z) ν :=
    ((φ n).continuous.mul w.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ z, (1/√(π*r)) * (φ n z * y z) + φ n z * w z ∂ν := by
      apply integral_congr_ae
      rw [hν]
      filter_upwards [domain_ae s.strict] with z hz
      rw [hd z hz]
      ring
    _ = _ := by
      rw [integral_add hy hw',integral_const_mul,hi,hh]
      ring

#print axioms identify_fourth

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
