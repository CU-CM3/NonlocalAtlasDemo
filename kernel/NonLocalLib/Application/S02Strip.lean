module

public import NonLocalLib.Application.S02Comparison
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Fourier decay from an analytic periodic extension

The two vertical integrals cancel by periodicity. One horizontal
contour gives exponential decay for positive indices, the other
for negative indices. Use any closed strip inside the analytic
extension domain.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace NonLocalLib.Application.S02.Strip

attribute [local instance] period_pos

local notation "T" => (2 * π)
local notation "J" => Complex.I

def mask (n : ℤ) (z : ℂ) := Complex.exp (-(n:ℂ)*J*z)

theorem mask_real (n : ℤ) (t : ℝ) :
    AddCircle.fourier (-n) (t : AddCircle T) = mask n t := by
  rw [AddCircle.fourier_coe_apply,mask]
  push_cast
  congr 1
  have h : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp

theorem mask_period (n : ℤ) (z : ℂ) : mask n (T+z) = mask n z := by
  rw [mask,mask,mul_add,Complex.exp_add,
    show -(n:ℂ)*J*T = ((-n:ℤ):ℂ)*(2*π*J) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem mask_norm (n : ℤ) (x y : ℝ) :
    ‖mask n (x+y*J)‖ = Real.exp ((n:ℝ)*y) := by
  rw [mask,Complex.norm_exp]
  simp

/-- Matching the line y = 0 is required only up to a null set
of the L² datum. The extension itself is periodic pointwise. -/
structure Extension (f : Periodic) (r : ℝ) (F : ℂ → ℂ) : Prop where
  pos : 0 < r
  smooth : DifferentiableOn ℂ F {z | |z.im| ≤ r}
  periodic : ∀ z : ℂ, F (T+z) = F z
  trace : ∃ g : AddCircle T → ℂ, (⇑f =ᵐ[AddCircle.haarAddCircle] g) ∧
    ∀ t : ℝ, g (t : AddCircle T) = F t

variable {f : Periodic} {r : ℝ} {F : ℂ → ℂ}

theorem Extension.real (h : Extension f r F) (n : ℤ) :
    coeff f n = (1/T) • ∫ t in (0:ℝ)..T, mask n t * F t := by
  obtain ⟨g,hg,gf⟩ := h.trace
  have e : coeff f n = AddCircle.fourierCoeff g n := by
    unfold coeff AddCircle.fourierCoeff
    apply integral_congr_ae
    filter_upwards [hg] with t ht
    rw [ht]
  simp only [e,AddCircle.fourierCoeff_eq_intervalIntegral g n 0, zero_add,
    mask_real, gf, smul_eq_mul]

theorem Extension.shift (h : Extension f r F) (n : ℤ) {y : ℝ} (hy : |y| ≤ r) :
    coeff f n = (1/T) • ∫ t in (0:ℝ)..T, mask n (t+y*J) * F (t+y*J) := by
  let G := fun z : ℂ => mask n z * F z
  let w : ℂ := T+y*J
  have re : w.re = T := by simp [w]
  have im : w.im = y := by simp [w]
  have hz : DifferentiableOn ℂ G (uIcc (0:ℂ).re w.re ×ℂ uIcc (0:ℂ).im w.im) := by
    apply DifferentiableOn.mul
    · apply Differentiable.differentiableOn
      unfold mask
      fun_prop
    apply h.smooth.mono
    intro z hmem
    have a := hmem.2
    rw [im,Complex.zero_im] at a
    change |z.im| ≤ r
    have hp := h.pos
    rw [abs_le] at hy ⊢
    rcases mem_uIcc.mp a with a|a <;> constructor <;> linarith
  have periodic (t : ℝ) : G (T+t*J) = G (t*J) := by
    unfold G
    rw [mask_period,h.periodic]
  have q := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G 0 w hz
  simp only [Complex.zero_re,Complex.zero_im,re,im,Complex.ofReal_zero,
    zero_mul,add_zero,zero_add,Complex.ofReal_mul,Complex.ofReal_ofNat,periodic,
    add_sub_cancel_right,sub_eq_zero] at q
  rw [h.real]
  exact congrArg ((1/T) • ·) q

theorem Extension.bound (h : Extension f r F) (y : ℝ) (hy : |y| ≤ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖coeff f n‖ ≤ Real.exp (n*y) * M := by
  have cont : ContinuousOn (fun t : ℝ => F (t+y*J)) (Icc 0 T) := by
    apply h.smooth.continuousOn.comp (f := fun t : ℝ => (t:ℂ)+y*J)
      (by fun_prop : ContinuousOn (fun t : ℝ => (t:ℂ)+y*J) (Icc 0 T))
    intro t _
    simpa using hy
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have hp : 0 < T := by positivity
  refine ⟨|B|,abs_nonneg _,fun n => ?_⟩
  rw [h.shift n hy, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/T)]
  have estimate (t : ℝ) (ht : t ∈ uIoc (0:ℝ) T) :
      ‖mask n (t+y*J)*F (t+y*J)‖ ≤ Real.exp (n*y)*|B| := by
    rw [uIoc_of_le hp.le] at ht
    rw [norm_mul,mask_norm]
    exact mul_le_mul_of_nonneg_left ((b t ⟨ht.1.le,ht.2⟩).trans (le_abs_self _)) (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const estimate)
    (by positivity : 0 ≤ 1/T)).trans_eq
  rw [sub_zero, abs_of_pos hp]
  field_simp

theorem Extension.decay (h : Extension f r F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖coeff f n‖ ≤ Real.exp (-r*|(n:ℝ)|) * M := by
  obtain ⟨P,hP,bP⟩ := h.bound r (abs_of_pos h.pos).le
  obtain ⟨Q,hQ,bQ⟩ := h.bound (-r) (by rw [abs_neg,abs_of_pos h.pos])
  refine ⟨P+Q,add_nonneg hP hQ,fun n => ?_⟩
  rcases le_total (n:ℝ) 0 with hn|hn
  · rw [abs_of_nonpos hn, show -r * -(n:ℝ) = n * r by ring]
    exact (bP n).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hQ) (Real.exp_pos _).le)
  rw [abs_of_nonneg hn,mul_comm (-r) (n:ℝ)]
  exact (bQ n).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hP) (Real.exp_pos _).le)

#print axioms Extension.decay

end NonLocalLib.Application.S02.Strip
