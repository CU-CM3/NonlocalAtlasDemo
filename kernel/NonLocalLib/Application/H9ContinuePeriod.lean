module

public import NonLocalLib.Application.H9ContinueContour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The period of each coefficient

Along z ↦ exp(−τ z), every term of a polynomial has a primitive
after multiplication by exp(t_n z). Only the coefficient of degree
n has a nonperiodic primitive.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {τ B δ : ℝ} {j n : ℕ}

def diskPoint (τ : ℝ) (z : ℂ) := exp (-(τ:ℂ)*z)

def weight (τ : ℝ) (n : ℕ) (z : ℂ) := exp ((n:ℂ)*τ*z)

theorem disk_deriv (τ : ℝ) (z : ℂ) :
    HasDerivAt (diskPoint τ) (-(τ:ℂ) * diskPoint τ z) z := by
  simpa only [diskPoint,mul_one,mul_comm (exp _)] using!
    ((hasDerivAt_id' z).const_mul (-(τ:ℂ))).cexp

theorem phase (τ : ℝ) (n j : ℕ) (z : ℂ) :
    weight τ n z * diskPoint τ z ^ j = exp (((n:ℂ)-j)*τ*z) := by
  rw [weight,diskPoint,← exp_natCast_mul,← exp_add]
  congr 1
  ring

theorem phase_succ (τ : ℝ) (n : ℕ) (z : ℂ) :
    weight τ n z * diskPoint τ z ^ (n+1) = diskPoint τ z := by
  rw [phase,Nat.cast_succ,diskPoint]
  congr 1
  ring

theorem periodic_basic (hB : τ*B = Real.pi) (x : ℝ) :
    exp ((τ:ℂ) * line x B) = exp ((τ:ℂ) * line x (-B)) := by
  have hp : (τ:ℂ)*B = (Real.pi:ℂ) := by exact_mod_cast hB
  simp only [line,ofReal_neg,mul_add,← mul_assoc,mul_neg,hp,exp_add,neg_mul,
    exp_neg_pi_mul_I,exp_pi_mul_I]

theorem periodic_disk (hB : τ*B = Real.pi) (x : ℝ) :
    diskPoint τ (line x B) = diskPoint τ (line x (-B)) := by
  simp only [diskPoint,neg_mul,exp_neg,periodic_basic hB x]

theorem periodic_weight (hB : τ*B = Real.pi) (n : ℕ) (x : ℝ) :
    weight τ n (line x B) = weight τ n (line x (-B)) := by
  simp only [weight,mul_assoc,exp_natCast_mul,periodic_basic hB x]

def antiderivative (τ : ℝ) (n j : ℕ) (z : ℂ) :=
  if j = n then z else ((((n:ℂ)-j)*τ)⁻¹ * exp (((n:ℂ)-j)*τ*z))

theorem primitive_deriv (hτ : 0 < τ) (n j : ℕ) (z : ℂ) :
    HasDerivAt (antiderivative τ n j) (weight τ n z * diskPoint τ z ^ j) z := by
  rw [phase]
  unfold antiderivative
  rcases eq_or_ne j n with rfl|hne
  · simpa using hasDerivAt_id' z
  · have hp : ((n:ℂ)-j)*τ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr
      (by exact_mod_cast hne.symm)) (by exact_mod_cast hτ.ne')
    simp only [hne,ite_false]
    have hh := ((hasDerivAt_id' z).const_mul (((n:ℂ)-j)*τ)).cexp
    apply (hh.const_mul (((n:ℂ)-j)*τ)⁻¹).congr_deriv
    rw [mul_one,mul_comm (exp _),inv_mul_cancel_left₀ hp]

theorem primitive_period (hB : τ*B = Real.pi) (n j : ℕ) (δ : ℝ) :
    antiderivative τ n j (line δ B) - antiderivative τ n j (line δ (-B)) =
      if j = n then (2:ℂ) * B * I else 0 := by
  rcases eq_or_ne j n with rfl|hne
  · simp only [antiderivative,ite_true,line,ofReal_neg]
    ring
  · simp only [antiderivative,hne,ite_false,← phase,periodic_weight hB,periodic_disk hB,sub_self]

#print axioms primitive_period

end NonLocalLib.Application.H9Continue
