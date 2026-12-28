module

public import NonLocalLib.Application.H3FifthKernelTransform
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Normalization of the time change on each positive time slice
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


def inverseScale (t β y : ℝ) := t/rootTime β y

theorem inverseScale_left (ht : 0 < t) (hb : 0 < β) (hy : 0 < y) :
    (t/inverseScale t β y)^β = y := by
  rw [inverseScale,div_div_cancel₀ ht.ne',scale_pow hb hy]

theorem scale_inverse (ht : 0 < t) (hb : 0 < β) (hx : 0 < x) :
    inverseScale t β ((t/x)^β) = x := by
  rw [inverseScale,rootTime,Real.rpow_rpow_inv (div_pos ht hx).le hb.ne',div_div_cancel₀ ht.ne']

theorem inverseScale_image (ht : 0 < t) (hb : 0 < β) :
    inverseScale t β '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact div_pos ht (scale_pos _ hy)
  intro hx
  exact ⟨(t/x)^β,Real.rpow_pos_of_pos (div_pos ht hx) _,scale_inverse ht hb hx⟩

theorem inverseScale_derivative (hb : 0 < β) (hy : 0 < y) (t : ℝ) :
    HasDerivAt (inverseScale t β) (-(t/(β*y*rootTime β y))) y := by
  have hp := scale_pos β hy
  have h := (hasDerivAt_const y t).div
    ((hasDerivAt_id' y).rpow_const (p := β⁻¹) (Or.inl hy.ne')) hp.ne'
  convert h using 1
  · rfl
  rw [Real.rpow_sub_one hy.ne']
  unfold rootTime at *
  field_simp
  ring

-- claim: H3-t5-1@1
/-- Journal p. 633, formula (4.7). The change of variables in the
stable density is a bijection of the positive half-line. Its absolute
Jacobian gives exactly the displayed mixing weight, a probability
density for every positive time. -/
theorem Stable.mixing_mass (h : Stable g β κ) (ht : 0 < t) :
    Integrable (fun y => mixing g β y t) ray ∧
    (∫ y in Ioi (0:ℝ), mixing g β y t) = 1 := by
  let J (y : ℝ) := -(t/(β*y*rootTime β y))
  have hd : ∀ y ∈ Ioi (0:ℝ), HasDerivWithinAt (inverseScale t β) (J y) (Ioi 0) y :=
    fun _ hy => (inverseScale_derivative h.exponent hy t).hasDerivWithinAt
  have hi : InjOn (inverseScale t β) (Ioi 0) := by
    intro x hx y hy he
    rw [← inverseScale_left ht h.exponent hx,he,inverseScale_left ht h.exponent hy]
  have he : EqOn (fun y => |J y| • g (inverseScale t β y)) (fun y => mixing g β y t) (Ioi 0) := by
    intro y hy
    have hv := h.exponent
    have hp := scale_pos β hy
    simp only [J,abs_neg,abs_of_pos (div_pos ht (mul_pos (mul_pos hv hy) hp)),smul_eq_mul,
      inverseScale,mixing]
  have h₁ := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi g
  have h₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi g
  rw [inverseScale_image ht h.exponent] at h₁ h₂
  exact ⟨(h₁.mp h.integrable).congr_fun he measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi he.symm).trans (h₂.symm.trans h.mass)⟩

namespace Stable
#print axioms mixing_mass
end Stable

end Kinetic

end NonLocalLib.Application.H3Fifth
