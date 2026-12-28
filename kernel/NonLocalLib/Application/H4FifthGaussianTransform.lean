module

public import NonLocalLib.Application.H4FifthGaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# An explicit transform without an assumed density for the stable clock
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

def pair (a r x : ℝ) := exp (-(x^2)/4) * exp (-a*(r/|x|)^2)

theorem pair_eq (ha : 0 < a) (r : ℝ) (hx : 0 < x) :
    pair a r x = exp (-(√a*r)) * G (√a*r) x := by
  rw [pair,G,← exp_add,← exp_add,abs_of_pos hx,phi]
  congr 1
  field_simp
  nlinarith [congrArg (fun z : ℝ => z * r^2) (Real.sq_sqrt ha.le)]

theorem half (ha : 0 < a) (hr : 0 < r) :
    ∫ x in Ioi 0, pair a r x = exp (-(√a*r)) * √π := by
  rw [← base (mul_pos (Real.sqrt_pos.mpr ha) hr),← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => pair_eq ha _ hx

theorem twice (ha : 0 < a) (hr : 0 < r) :
    ∫ x, pair a r x = 2 * (exp (-(√a*r)) * √π) := by
  have hh : ∫ x in Iio 0, pair a r x = exp (-(√a*r)) * √π := by
    have he : (fun y : ℝ => -y) '' Ioi 0 = Iio 0 := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact neg_neg_of_pos hy
      intro hx
      exact ⟨-x,neg_pos.mpr hx,neg_neg x⟩
    have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun y => -y) (-1) (Ioi 0) x :=
      fun x _ => (hasDerivAt_id' x).neg.hasDerivWithinAt
    rw [← he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd neg_injective.injOn,
      ← half ha hr]
    simp only [abs_neg,abs_one,one_smul,pair,neg_sq]
  have hp : exp (-(√a*r)) * √π ≠ 0 := by positivity
  have h₀ : IntegrableOn (pair a r) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact Integrable.of_integral_ne_zero (hh.trans_ne hp)
  have h₁ : IntegrableOn (pair a r) (Ioi 0) :=
    Integrable.of_integral_ne_zero ((half ha hr).trans_ne hp)
  have hd : Disjoint (Iic (0:ℝ)) (Ioi 0) := Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hx hy
  rw [← setIntegral_univ,← Iic_union_Ioi (a:=(0:ℝ)),
    setIntegral_union hd measurableSet_Ioi h₀ h₁,
    integral_Iic_eq_integral_Iio,hh,half ha hr,two_mul]

#print axioms twice

end Fold

end NonLocalLib.Application.H4.Fifth
