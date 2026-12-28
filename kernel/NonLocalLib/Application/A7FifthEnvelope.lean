module

public import NonLocalLib.Application.A7FifthSymbol
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Integrability of the fractional heat envelope
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

theorem exponential_integrable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : E => Real.exp (-(b * ‖x‖ ^ a))) := by
  rw [integrable_fun_norm_addHaar (volume : Measure E) (f:=fun t => Real.exp (-(b*t^a)))]
  simpa only [smul_eq_mul,rpow_natCast,neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _) : (-1:ℝ) < ((finrank ℝ E-1:ℕ):ℝ))
      ha hb

#print axioms exponential_integrable

end NonLocalLib.Application.A7.Fifth
