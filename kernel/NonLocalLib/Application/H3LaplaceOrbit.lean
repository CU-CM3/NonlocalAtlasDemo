module

public import NonLocalLib.Application.H3FifthProcessDensity
public import NonLocalLib.Kernel.ShiftResolvent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Laplace transform of a general bounded orbit

A uniform bound on the time-orbit test justifies interchange via the
zero-frequency integrability bound. The scale in the clock exponent
is kept in both the multiplier and its prefactor.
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

variable {F : ℝ → ℂ}

def convolve (g : ℝ → ℝ) (β : ℝ) (F : ℝ → ℂ) (r t : ℝ) :=
  ∫ y in Ioi (0:ℝ), (mixing g β y t : ℂ) * F (y+r)

theorem transferred (h : Stable g β κ) (hs : 0 < s)
    (hc : Continuous F) (hb : ∀ y, ‖F y‖ ≤ 1) (r : ℝ) :
    LaplaceIntegrable s (convolve g β F r) ∧
    laplace s (convolve g β F r) = ((κ*s^(β-1):ℝ):ℂ)*orbit F (κ*s^β) r := by
  let v := fun t y => ((exp (-s*t)*mixing g β y t : ℝ):ℂ)*F (y+r)
  have hi : Integrable (uncurry v) (ray.prod ray) := by
    have hf : Integrable (fun a : ℝ × ℝ => ((exp (-s*a.1)*mixing g β a.2 a.1 : ℝ):ℂ))
        (ray.prod ray) := by
      apply (h.mode_integrable hs (z := 0) (by simp)).congr
      filter_upwards with a
      change Kinetic.mode g β s 0 a.1 a.2 = _
      simp [Kinetic.mode]
    have hm : Measurable (fun a : ℝ × ℝ => F (a.2+r)) :=
      hc.measurable.comp (measurable_snd.add measurable_const)
    exact hf.mul_bdd hm.aestronglyMeasurable (Eventually.of_forall fun _ => hb _)
  have hv (t : ℝ) : (exp (-s*t) : ℂ)*convolve g β F r t = ∫ y in Ioi (0:ℝ), v t y := by
    rw [convolve,← integral_const_mul]
    simp only [v,Complex.ofReal_mul,mul_assoc]
  constructor
  · apply hi.integral_prod_left.congr
    exact Eventually.of_forall fun t => (hv t).symm
  rw [laplace,orbit]
  simp_rw [hv]
  rw [integral_integral_swap hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  dsimp only [v]
  rw [integral_mul_const,integral_complex_ofReal,(h.kernel_transform hs hy).2,
    Complex.ofReal_mul,mul_assoc]

#print axioms transferred

end NonLocalLib.Application.H3.Resolvent
