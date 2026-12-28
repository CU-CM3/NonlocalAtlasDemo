module

public import NonLocalLib.Application.H3TranslatedDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Distributional kinetic identity at general scale

For each Laplace argument the generator acts by the right derivative
of the forward convolution paired with a bounded continuous test. This
order of operations avoids taking a pointwise derivative of the singular
initial measure. The point source is the actual Gamma-normalized power.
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

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem source (hb : β < 1) (hs : 0 < s) (φ : E → ℂ) :
    LaplaceIntegrable s (injection β φ) ∧
    laplace s (injection β φ) = ((s^(β-1):ℝ):ℂ) * φ 0 := by
  have he : (fun t => (exp (-s*t):ℂ)*injection β φ t) =
      (fun t => ((exp (-s*t)*origin β t:ℝ):ℂ)*φ 0) := by
    funext t
    rw [injection,Complex.ofReal_mul,mul_assoc]
  unfold LaplaceIntegrable laplace
  rw [he,integral_mul_const,integral_complex_ofReal,origin_transform hb hs]
  exact ⟨(origin_integrable hb hs).ofReal.mul_const _,rfl⟩

/-- Laplace multiplier s^β, with the source distribution subtracted.
On the density (4.7), this is the transform of the generator term
precisely at unit scale. -/
def residual (μ : Measure E) (p u : ℝ → E → ℝ) (φ : E → ℂ) (β s : ℝ) :=
  ((s^β:ℝ):ℂ) * transform μ p u φ s 0 - laplace s (injection β φ)

/-- Equation (5.4) tested on the bounded continuous unit ball, with an
explicit multiplier on the generator. Includes all Laplace integrability
and the existence of the derivative, not merely a value of derivWithin. -/
def Equation (μ : Measure E) (p u : ℝ → E → ℝ) (β c : ℝ) :=
  ∀ φ : E → ℂ, Test φ → ∀ s > 0, LaplaceIntegrable s (injection β φ) ∧
    (∀ r ≥ 0, LaplaceIntegrable s (acted μ p u φ r)) ∧
    ∃ L : ℂ, HasDerivWithinAt (transform μ p u φ s) L (Ici 0) 0 ∧
      residual μ p u φ β s = (c:ℂ)*L

variable [SFinite μ] [μ.IsAddRightInvariant]

theorem variation (m : Increments P A) (d : Densities μ p) (hd : Marginals P A μ p)
    (h : Test φ) (hg : Stable g β κ) (hs : 0 < s) :
    HasDerivWithinAt (transform μ p (density g β p) φ s)
      ((κ:ℂ)*residual μ p (density g β p) φ β s) (Ici 0) 0 := by
  have ha := mul_pos hg.scale (Real.rpow_pos_of_pos hs β)
  have hv := (derivative (h.time m) (fun _ => h.bound _) ha).const_mul ((κ*s^(β-1):ℝ):ℂ)
  have hz := (transformed m d hd h hg hs le_rfl).2
  have h₀ := (source hg.below hs φ).2
  have he : (κ:ℂ)*residual μ p (density g β p) φ β s =
      ((κ*s^(β-1):ℝ):ℂ)*(((κ*s^β:ℝ):ℂ)*orbit (mean P A φ) (κ*s^β) 0 - mean P A φ 0) := by
    rw [residual,h₀,hz,initial m]
    simp only [Complex.ofReal_mul]
    ring
  rw [he]
  exact hv.congr (fun _ hr => (transformed m d hd h hg hs hr).2) hz

theorem kinetic (m : Increments P A) (d : Densities μ p) (hd : Marginals P A μ p)
    (hg : Stable g β κ) : Equation μ p (density g β p) β κ⁻¹ := by
  intro φ h s hs
  refine ⟨(source hg.below hs φ).1,fun _ hr => (transformed m d hd h hg hs hr).1,
    _,variation m d hd h hg hs,?_⟩
  rw [Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hg.scale.ne')]

#print axioms kinetic

end NonLocalLib.Application.H3.Resolvent
