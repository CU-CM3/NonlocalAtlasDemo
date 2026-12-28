module

public import NonLocalLib.Application.H3GeneralEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Detecting the clock scale by a bounded test

The test vanishes precisely at the origin. Any probability density
against an atomless reference measure gives it a strictly positive
integral, so the generator coefficient is observable.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

def probe (x : E) : ℂ := ((min ‖x‖ 1 : ℝ):ℂ)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem probe_test : Test (probe (E := E)) := by
  constructor
  · unfold probe
    fun_prop
  intro x
  rw [probe,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact min_le_right _ _

omit [SecondCountableTopology E] in
theorem probe_positive [NullSingletonClass μ] {f : E → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hi : Integrable f μ) (hm : (∫ x, f x ∂μ) = 1) :
    0 < ∫ x, f x * min ‖x‖ 1 ∂μ := by
  let u := fun x => f x * min ‖x‖ 1
  have hp : 0 ≤ᵐ[μ] u :=
    Eventually.of_forall fun x => mul_nonneg (hf x) (by positivity)
  have hg : Integrable u μ := by
    apply hi.mul_bdd ((continuous_norm.min continuous_const).aestronglyMeasurable)
    filter_upwards with x
    exact (Real.norm_of_nonneg (by positivity : 0 ≤ min ‖x‖ 1)).trans_le (min_le_right _ _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hp) (Ne.symm ?_)
  intro hz
  have h := (integral_eq_zero_iff_of_nonneg_ae hp hg).mp hz
  have hn : ∀ᵐ x ∂μ, x ≠ (0:E) := by
    rw [ae_iff]
    simp
  have he : f =ᵐ[μ] 0 := by
    filter_upwards [h,hn] with x hx hx'
    exact (mul_eq_zero.mp hx).resolve_right (lt_min (norm_pos_iff.mpr hx') one_pos).ne'
  rw [integral_congr_ae he] at hm
  simp at hm

omit [BorelSpace E] [SecondCountableTopology E] in
theorem probe_integral (μ : Measure E) (f : E → ℝ) :
    spectral μ probe f = ((∫ x, f x * min ‖x‖ 1 ∂μ : ℝ) : ℂ) := by
  simp only [spectral,probe,← integral_complex_ofReal,Complex.ofReal_mul]

#print axioms probe_positive

end NonLocalLib.Application.H3.Resolvent
