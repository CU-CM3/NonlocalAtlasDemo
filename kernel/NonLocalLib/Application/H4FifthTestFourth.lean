module

public import NonLocalLib.Application.H4FifthTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Fourth-order uniqueness without a singular resolvent denominator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v d e : ℝ → E} {β a t : ℝ} {μ : ℕ → ℝ} {J : ℕ → E →L[ℝ] ℝ}

/-- The forcing can depend on n and t. Only cancellation of identical
forcing in a comparison is needed. -/
def Fourth (μ : ℕ → ℝ) (J : ℕ → E →L[ℝ] ℝ) (F : ℕ → ℝ → ℝ) (u d : ℝ → E) :=
  ∀ n t, 0 < t → J n (d t) = F n t + (μ n)^2 * J n (u t)

theorem vanish {z : ℝ → ℝ} {k : ℝ} (hz : Continuous z) (h₀ : z 0 = 0)
    (hd : ∀ r > 0, HasDerivAt z (k*z r) r) (ht : 0 < t) : z t = 0 := by
  let w := fun r => exp (-k*r) * z r
  have hc : Continuous w := (continuous_const.mul continuous_id).rexp.mul hz
  have he (r : ℝ) (hr : 0 < r) : HasDerivAt w 0 r := by
    have h := (((hasDerivAt_id' r).const_mul (-k)).exp).mul (hd r hr)
    rw [show exp (-k*r) * (-k * 1) * z r + exp (-k*r) * (k*z r) = 0 by ring] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc.continuousOn
    (f':=fun _ => (0:ℝ)) (fun r hr => he r hr.1) (continuous_const.intervalIntegrable _ _)
  simp only [w,h₀,mul_zero,sub_zero,intervalIntegral.integral_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (exp_pos _).ne'

-- claim: H4-t4-1@1
/-- Projecting the difference of two fourth-order evolutions gives
a scalar homogeneous ODE for every mode. The proof works on each
finite time interval, including the initial point by continuity. -/
theorem fourth {F : ℕ → ℝ → ℝ} (hJ : Separates J)
    (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ t > 0, HasDerivAt u (d t) t) (he : ∀ t > 0, HasDerivAt v (e t) t)
    (hf : Fourth μ J F u d) (hg : Fourth μ J F v e)
    (hz : u 0 = v 0) (ht : 0 < t) : u t = v t := by
  apply hJ
  intro n
  apply sub_eq_zero.mp
  refine vanish (z:=fun s => J n (u s) - J n (v s)) (k:=μ n^2)
    (((J n).continuous.comp hu).sub ((J n).continuous.comp hv))
    (by rw [hz,sub_self]) ?_ ht
  intro s hs
  have hh := ((J n).hasFDerivAt.comp_hasDerivAt s (hd _ hs)).sub
    ((J n).hasFDerivAt.comp_hasDerivAt s (he _ hs))
  rw [hf n s hs,hg n s hs,add_sub_add_left_eq_sub,← mul_sub] at hh
  exact hh

#print axioms fourth

end Unique

end NonLocalLib.Application.H4.Fifth
