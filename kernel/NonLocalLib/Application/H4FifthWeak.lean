module

public import NonLocalLib.Application.H4FifthSpectralFourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Integration by parts for the full spatial series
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
variable [MeasurableSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D] [CompactSpace D] {ν : Measure D}
    {h k : D → ℝ} {y : D → V}

/-- The action of a test pair on all eigenfunctions. Here k represents
the formal adjoint applied to the test h. -/
def EigenTest (ν : Measure D) (μ : ℕ → ℝ) (f : ℕ → D → ℝ) (h k : D → ℝ) :=
  ∀ n, (∫ z, k z * f n z ∂ν) = -μ n * (∫ z, h z * f n z ∂ν)

theorem vector_integrable (hh : Integrable h ν) (hx : Continuous x) :
    Integrable (fun z => h z • x z) ν := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hx.continuousOn
  refine (hh.norm.mul_const M).mono'
    (hh.aestronglyMeasurable.smul hx.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hM _ (mem_univ _)) (norm_nonneg _)

theorem pair_integral (hh : Integrable h ν) (hx : Continuous x) (e : V →L[ℝ] ℝ) :
    e (∫ z, h z • x z ∂ν) = ∫ z, h z * e (x z) ∂ν := by
  rw [← e.integral_comp_comm (vector_integrable hh hx)]
  simp only [map_smul,smul_eq_mul]

theorem weak_series (hh : Integrable h ν) (hk : Integrable k ν)
    (hx : Continuous x) (hy : Continuous y) (htest : EigenTest ν μ f h k)
    {c : ℕ → ℝ} (hs : ∀ n z, x z n = c n * f n z)
    (hv : ∀ n z, y z n = -μ n * (c n * f n z)) :
    (∫ z, k z * total (x z) ∂ν) = ∫ z, h z * total (y z) ∂ν := by
  rw [← pair_integral hk hx,← pair_integral hh hy]
  apply congrArg total
  apply lp.ext
  funext n
  change proj n _ = proj n _
  rw [pair_integral hk hx,pair_integral hh hy]
  have hl (z : D) : k z * proj n (x z) = c n * (k z * f n z) := by
    change k z * x z n = _
    rw [hs n z]
    ring
  have hr (z : D) : h z * proj n (y z) = (-μ n*c n) * (h z * f n z) := by
    change h z * y z n = _
    rw [hv n z]
    ring
  simp_rw [hl,hr,integral_const_mul,htest n]
  ring

#print axioms weak_series

end Modes

end NonLocalLib.Application.H4.Fifth
