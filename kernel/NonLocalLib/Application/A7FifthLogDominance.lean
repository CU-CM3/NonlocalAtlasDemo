module

public import NonLocalLib.Application.A7FifthLogPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A fixed ball is sufficient for logarithmic diffusion

For scaled radius z ≥ 1, write L = log(S / z) with S = √(t log t).
The inequality log z ≤ z − 1 yields z L ≥ log S whenever L ≥ 1.
Thus a single integrable exponential controls the whole inner ball
without a moving cutoff.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

variable {c z : ℝ}

theorem log_scale_bound (ht : exp 1 < t) (hz : 1 ≤ z)
    (hr : z / scale t < exp (-1)) :
    z * log t / 2 ≤ (z / scale t)^2 * (-log (z / scale t)) * t * log t := by
  have ht' : 1 < t := (one_lt_exp_iff.mpr one_pos).trans ht
  have hp := zero_lt_one.trans ht'
  have hl : 1 < log t := (lt_log_iff_exp_lt hp).mpr ht
  have h0 := zero_lt_one.trans hl
  have hz' := zero_lt_one.trans_le hz
  have hs := scale_pos ht'
  have hd : 1 ≤ -log (z / scale t) := by
    have ha := log_lt_log (div_pos hz' hs) hr
    rw [log_exp] at ha
    linarith
  have hlog : log t / 2 ≤ log (scale t) := by
    rw [scale,log_sqrt (mul_pos hp h0).le,log_mul hp.ne' h0.ne']
    linarith [log_nonneg hl.le]
  have hkey : log t / 2 ≤ z * (-log (z / scale t)) := by
    have hm := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hz)
    rw [log_div hz'.ne' hs.ne'] at hm ⊢
    linarith [log_le_sub_one_of_pos hz']
  rw [div_pow,show scale t ^ 2 = t * log t from Real.sq_sqrt (mul_pos hp h0).le]
  calc
    _ = z * (log t / 2) := by ring
    _ ≤ z * (z * (-log (z / scale t))) :=
      mul_le_mul_of_nonneg_left hkey hz'.le
    _ = _ := by field_simp

def LogBound (J : X → ℝ) (c r : ℝ) :=
  ∀ ξ : X, ξ ≠ 0 → ‖ξ‖ < r → 2*π*‖ξ‖ < exp (-1) ∧ c / 2 * shape ‖ξ‖ ≤ loss J ξ

theorem logExpansion.bound (g : logExpansion J c) (hc : 0 < c) :
    ∃ r > 0, LogBound J c r := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhdsWithin_iff.mp
    (g.cycles (Ici_mem_nhds (half_lt_self hc)))
  have hp : 0 < 2 * π := by positivity
  refine ⟨min r (exp (-1)/(2*π)),lt_min hr (by positivity),fun ξ hx hξ => ?_⟩
  have hs : 2 * π * ‖ξ‖ < exp (-1) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hp).mp (lt_min_iff.mp hξ).2
  have hb := mul_pos hp (norm_pos_iff.mpr hx)
  have hn : 0 < shape ‖ξ‖ :=
    mul_pos (sq_pos_of_pos hb) (neg_pos.mpr
      (log_neg hb (hs.trans (exp_lt_one_iff.mpr (by norm_num)))))
  refine ⟨hs,(le_div_iff₀ hn).mp ?_⟩
  exact he (show ξ ∈ Metric.ball (0:X) r ∩ ({0}ᶜ : Set X) from
    ⟨by simpa using (lt_min_iff.mp hξ).1,hx⟩)

#print axioms log_scale_bound
#print axioms logExpansion.bound

end NonLocalLib.Application.A7.Fifth
