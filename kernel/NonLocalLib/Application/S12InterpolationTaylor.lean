module

public import NonLocalLib.Kernel.CubicSpline
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Univariate remainders for synchronized approximation

Leng, Tian, Trask and Foster, arXiv:2001.00649v2, Lemma 4.6,
p. 16. Each remainder only uses a bound on the highest
derivative, with no lower derivative bounds on the line.
Constants are chosen for uniformity rather than sharpness.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

def Diff (f g : ℝ → ℝ) : Prop := ∀ x, HasDerivAt f (g x) x

variable {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x y R M : ℝ}

theorem local_step (d : Diff f f₁) (hm : 0 ≤ M)
    (b : ∀ z, |z-x| ≤ R → |f₁ z| ≤ M) (hy : |y-x| ≤ R) :
    |f y - f x| ≤ M*R := by
  have hr := (abs_nonneg _).trans hy
  let s := Icc (x-R) (x+R)
  have e : x ∈ s := ⟨sub_le_self _ hr,le_add_of_nonneg_right hr⟩
  have t : y ∈ s := by
    obtain ⟨l,u⟩ := abs_le.mp hy
    exact ⟨by linarith,by linarith⟩
  have k (z : ℝ) (hz : z ∈ s) : ‖deriv f z‖ ≤ M := by
    rw [(d z).deriv, Real.norm_eq_abs]
    exact b z (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (d z).differentiableAt) k e t
  simp only [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hy hm)

theorem first_error (d : Diff f f₁) (hm : 0 ≤ M)
    (b : ∀ z, |f₁ z| ≤ M) (hy : |y-x| ≤ R) : |f y - f x| ≤ M*R :=
  local_step d hm (fun z _ => b z) hy

theorem linear_error (d : Diff f f₁) (d₁ : Diff f₁ f₂) (hm : 0 ≤ M)
    (b : ∀ z, |f₂ z| ≤ M) (hy : |y-x| ≤ R) :
    |f y - (f x + f₁ x*(y-x))| ≤ M*R^2 := by
  have hr := (abs_nonneg _).trans hy
  have k : Diff (fun t => f t - f₁ x*(t-x)) (fun t => f₁ t - f₁ x) := by
    intro t
    simpa using (d t).fun_sub (((hasDerivAt_id' t).sub_const x).const_mul (f₁ x))
  have e := local_step k (mul_nonneg hm hr) (fun _ hz => first_error d₁ hm b hz) hy
  simp only [sub_self,mul_zero,sub_zero] at e
  convert e using 1
  · apply congrArg abs; ring
  · ring

theorem quadratic_error (d : Diff f f₁) (d₁ : Diff f₁ f₂) (d₂ : Diff f₂ f₃)
    (hm : 0 ≤ M) (b : ∀ z, |f₃ z| ≤ M) (hy : |y-x| ≤ R) :
    |f y - (f x + f₁ x*(y-x) + f₂ x*(y-x)^2/2)| ≤ M*R^3 := by
  have k : Diff (fun t => f t - (f₁ x*(t-x) + f₂ x*(t-x)^2/2))
      (fun t => f₁ t - (f₁ x + f₂ x*(t-x))) := by
    intro t
    have h := (hasDerivAt_id' t).sub_const x
    convert (d t).fun_sub ((h.const_mul (f₁ x)).fun_add
      (((h.pow 2).const_mul (f₂ x)).div_const 2)) using 1
    norm_num
    ring
  have e := local_step k (mul_nonneg hm (sq_nonneg R))
    (fun _ hz => linear_error d₁ d₂ hm b hz) hy
  simp only [sub_self,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,add_zero] at e
  convert e using 1
  · apply congrArg abs; ring
  · ring

theorem cubic_error (d : Diff f f₁) (d₁ : Diff f₁ f₂) (d₂ : Diff f₂ f₃)
    (d₃ : Diff f₃ f₄) (hm : 0 ≤ M) (b : ∀ z, |f₄ z| ≤ M) (hy : |y-x| ≤ R) :
    |f y - (f x + f₁ x*(y-x) + f₂ x*(y-x)^2/2 + f₃ x*(y-x)^3/6)| ≤ M*R^4 := by
  have hr := (abs_nonneg _).trans hy
  have k : Diff (fun t => f t - (f₁ x*(t-x) + f₂ x*(t-x)^2/2 + f₃ x*(t-x)^3/6))
      (fun t => f₁ t - (f₁ x + f₂ x*(t-x) + f₃ x*(t-x)^2/2)) := by
    intro t
    have h := (hasDerivAt_id' t).sub_const x
    convert (d t).fun_sub (((h.const_mul (f₁ x)).fun_add
      (((h.pow 2).const_mul (f₂ x)).div_const 2)).fun_add
      (((h.pow 3).const_mul (f₃ x)).div_const 6)) using 1
    norm_num
    ring
  have e := local_step k (mul_nonneg hm (pow_nonneg hr 3))
    (fun _ hz => quadratic_error d₁ d₂ d₃ hm b hz) hy
  norm_num at e
  convert e using 1
  · apply congrArg abs; ring
  · ring

#print axioms cubic_error

end NonLocalLib.Application.S12.Interpolation
