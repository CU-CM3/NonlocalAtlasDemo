module

public import NonLocalLib.Application.H3FifthDensity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Laplace transform of the kernel in the inverse-clock density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}


def rootTime (β y : ℝ) := y^(β⁻¹)

def mixing (g : ℝ → ℝ) (β y t : ℝ) :=
  t/(β*y*rootTime β y)*g (t/rootTime β y)

theorem scale_pow (hβ : 0 < β) (hy : 0 < y) : (rootTime β y)^β = y :=
  Real.rpow_inv_rpow hy.le hβ.ne'

theorem scale_pos (β : ℝ) (hy : 0 < y) : 0 < rootTime β y := Real.rpow_pos_of_pos hy _

theorem Stable.mixing_nonneg (h : Stable g β κ) (hy : 0 < y) (ht : 0 < t) :
    0 ≤ mixing g β y t :=
  mul_nonneg (div_nonneg ht.le (mul_pos (mul_pos h.exponent hy) (scale_pos β hy)).le)
    (h.positive _ (div_pos ht (scale_pos β hy)))

theorem Stable.scaled_integrand (h : Stable g β κ) (hy : 0 < y) (s x : ℝ) :
    exp (-s*(rootTime β y*x))*mixing g β y (rootTime β y*x) =
    (β*y)⁻¹ * weighted g (s*rootTime β y) x := by
  have hc := scale_pos β hy
  have hp := h.exponent
  rw [mixing,weighted,mul_div_cancel_left₀ _ hc.ne',show -s*(rootTime β y*x) =
    -(s*rootTime β y)*x by ring]
  field_simp

-- claim: H3-t5-1@1
/-- Journal pp. 633 and 637. Derive the Laplace transform of the
inverse-clock density in (4.7) by differentiating the stable transform.
The parameter κ is retained to distinguish the unit scale in the proof
of Theorem 5.1 from an arbitrary positive scale in (2.3). -/
theorem Stable.kernel_transform (h : Stable g β κ) (hs : 0 < s) (hy : 0 < y) :
    Integrable (fun t => exp (-s*t)*mixing g β y t) ray ∧
    (∫ t in Ioi (0:ℝ), exp (-s*t)*mixing g β y t) =
      κ*s^(β-1)*exp (-(κ*s^β)*y) := by
  have hc := scale_pos β hy
  have hp := h.exponent
  obtain ⟨hi,he⟩ := h.derivative (mul_pos hs hc)
  let f (t : ℝ) := exp (-s*t)*mixing g β y t
  have heq : (fun x => f (rootTime β y*x)) = fun x => (β*y)⁻¹ * weighted g (s*rootTime β y) x :=
    funext (h.scaled_integrand hy s)
  constructor
  · change IntegrableOn f (Ioi (0:ℝ))
    have hh := integrableOn_Ioi_comp_mul_left_iff f 0 hc
    rw [mul_zero,heq] at hh
    exact hh.mp (hi.const_mul _)
  change (∫ t in Ioi (0:ℝ), f t) = _
  have hh := integral_comp_mul_left_Ioi' f 0 hc
  rw [mul_zero,heq,integral_const_mul,he,smul_eq_mul] at hh
  rw [← hh,Real.mul_rpow hs.le hc.le,Real.mul_rpow hs.le hc.le,
    Real.rpow_sub_one hc.ne',scale_pow hp hy,show -κ*(s^β*y) = -(κ*s^β)*y by ring]
  field_simp

namespace Stable
#print axioms kernel_transform
end Stable

end Kinetic

end NonLocalLib.Application.H3Fifth
