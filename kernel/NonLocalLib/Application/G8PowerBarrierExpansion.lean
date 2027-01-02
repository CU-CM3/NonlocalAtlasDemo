module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierScalar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · from a scalar Taylor bound to the radial polynomial
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

def curve (β l m : ℝ) := β*m + β*(β-2)*l^2

theorem cubic (β : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ l m s : ℝ, |l| ≤ 2 → |m| ≤ 4 → 0 < s → s ≤ 1/16 →
      |(1 + (2*l*s+m*s^2))^(β/2)-1-s*(β*l)-s^2/2*curve β l m| ≤ U*s^3 := by
  let a := β/2
  obtain ⟨C,hC,hT⟩ := scalar a
  refine ⟨125*C + 24*|a*(a-1)|,by positivity,?_⟩
  intro l m s hl hm hs ht
  let u := 2*l*s + m*s^2
  have he (j : ℝ) (hj : 0 ≤ j) : |j*l*s + m*s^2| ≤ (j*2+1)*s := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg hj,abs_of_pos hs]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hj) hs.le
    have h2 := mul_le_mul_of_nonneg_right hm (sq_nonneg s)
    linarith only [h1,h2,mul_le_mul_of_nonneg_right ht hs.le,hs]
  have hu : |u| ≤ 5*s := by unfold u; linarith only [he 2 (by norm_num)]
  have hr := hT u (by linarith)
  have hb : |u^2 - 4*l^2*s^2| ≤ 48*s^3 := by
    rw [show u^2-4*l^2*s^2 = (4*l*s+m*s^2)*m*s^2 by unfold u; ring,
      abs_mul,abs_mul,abs_pow,abs_of_pos hs]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul (he 4 (by norm_num)) hm (abs_nonneg _) (by positivity)) (sq_nonneg s)).trans
    linarith only [show 0 < s^3 by positivity]
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu 3) hC
  have hd := mul_le_mul_of_nonneg_left hb (abs_nonneg (a*(a-1)))
  have hi : |a*(a-1)*(u^2-4*l^2*s^2)| ≤ |a*(a-1)| * (48*s^3) := by
    rw [abs_mul]
    exact hd
  have hq : (1 + (2*l*s+m*s^2))^(β/2)-1-s*(β*l)-s^2/2*curve β l m =
      ((1+u)^a - (1+a*u+a*(a-1)*u^2/2)) + (a*(a-1)*(u^2-4*l^2*s^2))/2 := by
    dsimp [u,a,curve]
    ring
  rw [hq]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  linarith only [hr,hc,hi]

end NonLocalLib.Application.G8.PowerBarrier
