module

public import NonLocalLib.Application.S02ModeSystem
public import NonLocalLib.Kernel.MassDissipation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Uniform high order estimate

The derivative of the mass pays for the H¹ cost of multiplying the
three Fourier polynomials. Both constants are independent of the
chosen finite set of retained frequencies.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S02.Allen

open MeasureTheory Real Set Filter Topology NonLocalLib.Kernel
open scoped ComplexConjugate RealInnerProductSpace
attribute [local instance] period_pos

def charge (ε : ℝ) := 4374 * embed / ε^2
def growth (ε : ℝ) := 2 + 8748*embed + 2*charge ε
def ceiling (ε T A : ℝ) := exp (charge ε + growth ε * T) * A

theorem charge_nn (ε : ℝ) : 0 ≤ charge ε := by
  have := embed_nonneg
  unfold charge
  positivity

theorem growth_nn (ε : ℝ) : 0 ≤ growth ε := by
  have := embed_nonneg
  have c := charge_nn ε
  unfold growth
  positivity

variable {s : Finset ℤ} {ε T A : ℝ} {a : ℝ → Coeff}

theorem absorb (he : 0 < ε) {m g y d v w : ℝ} (massle : m ≤ 1) (hy : 0 ≤ y)
    (low : w ≤ 2*(m - m^2) - 2*ε^2*g)
    (highle : v ≤ (2+8748*embed*(m+g))*y - 2*ε^2*d) :
    v + (charge ε*w - growth ε)*y ≤ -(2*ε^2*d) := by
  have c := charge_nn ε
  have id : charge ε * (2*ε^2*g) = 8748*embed*g := by
    unfold charge
    field_simp
    ring
  have low' : charge ε*w ≤ 2*charge ε - 8748*embed*g := by
    rw [← id]
    nlinarith only [mul_le_mul_of_nonneg_left low c,
      mul_le_mul_of_nonneg_left massle c, mul_nonneg c (sq_nonneg m)]
  have aux : (2+8748*embed*(m+g)) + (charge ε*w - growth ε) ≤ 0 := by
    unfold growth
    linarith only [low', mul_le_mul_of_nonneg_left massle embed_nonneg]
  linarith only [mul_le_mul_of_nonneg_right aux hy, highle]

theorem Modes.integrated (p : Modes s T ε a) (he : 0 < ε) (init : mass s (a 0) ≤ 1)
    (bound : high s (a 0) ≤ A) {t : ℝ} (ht : t ∈ Icc 0 T) :
    high s (a t) + (∫ r in (0:ℝ)..t, 2 * ε^2 * fourth s (a r)) ≤ ceiling ε T A := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hD : ContinuousOn (fun r => 2 * ε^2 * fourth s (a r)) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_finsetSum s fun n hn =>
      continuousOn_const.mul ((p.cont n hn).norm.pow 2))
  have b := Evolution.coupledBound hT (charge_nn ε) (growth_nn ε) p.high_cont
    p.mass_cont hD (fun r _ => ⟨high_nonneg ..,mass_nonneg ..,
      mul_nonneg (by positivity) (fourth_nonneg ..)⟩)
    (fun r hr => by
      obtain ⟨v,hv,V⟩ := p.high_slope hr
      obtain ⟨w,hw,W⟩ := p.mass_slope hr
      exact ⟨v,w,hv,hw,absorb he (p.mass_limit init (Ioo_subset_Icc_self hr))
        (high_nonneg ..) W V⟩) ht
  apply b.trans
  exact mul_le_mul (exp_le_exp.mpr (add_le_add_left
    (mul_le_of_le_one_right (charge_nn ε) init) _)) bound (high_nonneg ..) (exp_pos _).le

theorem Modes.point_bound (p : Modes s T ε a) (he : 0 < ε) (init : mass s (a 0) ≤ 1)
    (bound : high s (a 0) ≤ A) {t : ℝ} (ht : t ∈ Icc 0 T) :
    high s (a t) ≤ ceiling ε T A := by
  have b : 0 ≤ ∫ r in (0:ℝ)..t, 2 * ε^2 * fourth s (a r) :=
    intervalIntegral.integral_nonneg ht.1 fun r _ =>
      mul_nonneg (by positivity) (fourth_nonneg ..)
  exact (le_add_of_nonneg_right b).trans (p.integrated he init bound ht)

theorem Modes.fourth_cost (p : Modes s T ε a) (he : 0 < ε) (init : mass s (a 0) ≤ 1)
    (bound : high s (a 0) ≤ A) (hT : 0 ≤ T) :
    (∫ r in (0:ℝ)..T, ‖diag s biharmonic (a r)‖) ≤ T + ceiling ε T A / (2*ε^2) := by
  have limits := p.integrated he init bound (right_mem_Icc.mpr hT)
  rw [intervalIntegral.integral_const_mul] at limits
  have b : (∫ r in (0:ℝ)..T, fourth s (a r)) ≤ ceiling ε T A / (2*ε^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [limits,high_nonneg s (a T)]
  have f : ContinuousOn (fun r => fourth s (a r)) (Icc 0 T) :=
    continuousOn_finsetSum s fun n hn => continuousOn_const.mul ((p.cont n hn).norm.pow 2)
  have g : ContinuousOn (fun r => diag s biharmonic (a r)) (Icc 0 T) :=
    continuousOn_finsetSum s fun n hn => (continuousOn_const.mul (p.cont n hn)).smul continuousOn_const
  have f' : IntervalIntegrable (fun r => fourth s (a r)) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact f)
  have g' : IntervalIntegrable (fun r => ‖diag s biharmonic (a r)‖) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact g.norm)
  apply le_trans (intervalIntegral.integral_mono_on hT g'
    ((intervalIntegrable_const (c := (1:ℝ))).add f') (fun r _ => by
      rw [← fourth_norm]
      nlinarith [sq_nonneg (‖diag s biharmonic (a r)‖-1)]))
  rw [intervalIntegral.integral_add intervalIntegrable_const f', intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_one]
  exact add_le_add_right b _

#print axioms Modes.fourth_cost

end NonLocalLib.Application.S02.Allen
