module

public import NonLocalLib.Application.H7ContinueMeshElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# H7 · Boundary cancellation from the flat Dirichlet trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

def tangent (n : Plane d) (i j : Fin d) :=
  EuclideanSpace.single i (n j) - EuclideanSpace.single j (n i)

theorem tangent_sum (n : Plane d) (i j : Fin d) (q : Fin d → ℝ) :
    (∑ a, q a * tangent n i j a) = q i * n j - q j * n i := by
  simp [tangent,EuclideanSpace.single,PiLp.single_apply,mul_sub,mul_ite,
    Finset.sum_sub_distrib]

theorem tangent_inner (n g : Plane d) (i j : Fin d) :
    ⟪g,tangent n i j⟫ = n j * g i - n i * g j := by
  simp [tangent,inner_sub_right,EuclideanSpace.inner_single_right]

theorem tangent_quad (n : Plane d) (i j : Fin d) (Q : Fin d → Fin d → ℝ)
    (hs : Q j i = Q i j) :
    quad Q (tangent n i j) =
      (n j)^2 * Q i i - 2 * n i * n j * Q i j + (n i)^2 * Q j j := by
  let w := tangent n i j
  have he (a : Fin d) :
      (∑ b, Q a b * (w a * w b)) =
      (Q a i * n j - Q a j * n i) * w a := by
    simp_rw [mul_comm (w a),← mul_assoc,← Finset.sum_mul]
    rw [show w = tangent n i j from rfl,tangent_sum]
  change (∑ a, ∑ b, Q a b * (w a * w b)) = _
  simp_rw [he]
  rw [show w = tangent n i j from rfl,tangent_sum,hs]
  ring

/-- The value and the first two tangential derivatives vanish along an
open face where the Dirichlet test has zero trace. -/
theorem Jet.flat (f : Jet d) (x n : Plane d) (i j : Fin d)
    (hs : f.second x j i = f.second x i j)
    (hz : ∀ᶠ s : ℝ in 𝓝 0, f.value (x+s • tangent n i j) = 0) :
    n j * f.grad x i - n i * f.grad x j = 0 ∧
    (n j)^2 * f.second x i i - 2 * n i * n j * f.second x i j +
      (n i)^2 * f.second x j j = 0 := by
  let w := tangent n i j
  have he : (fun s : ℝ => f.value (x+s • w)) =ᶠ[𝓝 0] fun _ => (0:ℝ) := hz
  have hd : (fun s : ℝ => ⟪f.grad (x+s • w),w⟫) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [he.eventuallyEq_nhds] with s hh
    exact ((f.along x w s).congr_of_eventuallyEq hh.symm).unique (hasDerivAt_const s 0)
  have hq := ((f.twice x w 0).congr_of_eventuallyEq hd.symm).unique (hasDerivAt_const 0 0)
  have hp := hd.eq_of_nhds
  simpa only [w,zero_smul,add_zero,tangent_inner,tangent_quad _ _ _ _ hs] using And.intro hp hq

theorem cancellation {a b p q A B C : ℝ} (hp : b*p-a*q = 0)
    (hh : b^2*A-2*a*b*B+a^2*C = 0) :
    p*C*a - p*B*b = -(q*A*b - q*B*a) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    have h₁ : p = 0 := by
      rw [zero_mul,sub_zero] at hp
      exact (mul_eq_zero.mp hp).resolve_left hb
    have h₂ : A = 0 := by
      simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hb)
    simp [h₁,h₂]
  apply mul_left_cancel₀ ha
  linear_combination p * hh + (a*B-b*A) * hp

#print axioms Jet.flat
#print axioms cancellation

end NonLocalLib.Application.H7Continue
