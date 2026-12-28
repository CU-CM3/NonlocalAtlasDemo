module

public import NonLocalLib.Application.H4FifthGaussianMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A reciprocal symmetry computes the inverse Gaussian transform
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
variable {b a r x : ℝ}

namespace Fold

theorem weighted (hb : 0 < b) :
    ∫ x in Ioi 0, (1/2+b/x^2) * G b x = √π := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (phi b) (1/2+b/x^2) (Ioi 0) x :=
    fun _ hx => deriv_phi hx
  have hi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd (mono hb).injOn
    (fun y => exp (-1*y^2))
  rw [onto hb,setIntegral_univ,integral_gaussian,div_one] at hi
  rw [hi]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x _
  dsimp only
  rw [abs_of_nonneg (by positivity),smul_eq_mul,neg_one_mul,G]

theorem reflection (hb : 0 < b) :
    ∫ x in Ioi 0, (2*b/x^2) * G b x = ∫ x in Ioi 0, G b x := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (psi b) (-(2*b/x^2)) (Ioi 0) x :=
    fun _ hx => deriv_psi hx
  have hi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd (anti hb).injOn (G b)
  rw [recur hb] at hi
  rw [hi]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  dsimp only
  rw [symmetry hb hx,abs_neg,abs_of_nonneg (by positivity),smul_eq_mul]

theorem base (hb : 0 < b) : ∫ x in Ioi 0, G b x = √π := by
  have hw : IntegrableOn (fun x => (1/2+b/x^2) * G b x) (Ioi 0) :=
    Integrable.of_integral_ne_zero ((weighted hb).trans_ne (by positivity))
  have hg : IntegrableOn (G b) (Ioi 0) := by
    apply (hw.const_mul 2).mono' ((by unfold G phi; fun_prop : Measurable (G b)).aestronglyMeasurable)
    filter_upwards with x
    have hp : 0 < G b x := exp_pos _
    change ‖G b x‖ ≤ 2 * ((1/2+b/x^2) * G b x)
    rw [Real.norm_of_nonneg hp.le]
    nlinarith [mul_nonneg (by positivity : 0 ≤ b/x^2) hp.le]
  have he : (fun x => (2*b/x^2) * G b x) =
      fun x => 2*((1/2+b/x^2) * G b x) - G b x := by
    funext x
    ring
  have hr := reflection hb
  rw [he,integral_sub (hw.const_mul 2) hg,integral_const_mul,weighted hb] at hr
  linarith

#print axioms base

end Fold

end NonLocalLib.Application.H4.Fifth
