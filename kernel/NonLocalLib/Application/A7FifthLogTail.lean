module

public import NonLocalLib.Application.A7FifthLogBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A uniform spectral gap off the fixed ball

The heat coefficient grows like log t, so the common spectral gap
for the fixed coefficient remains valid after time e.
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

variable {c : ℝ}

theorem polynomial_log (p : ℝ) (hp : 0 ≤ p) (hb : 0 < b) :
    Tendsto (fun t => (t * log t) ^ p * exp (-b*t)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * p) b hb)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg (mul_pos (zero_lt_one.trans ht) (log_pos ht)).le p)
      (exp_pos _).le
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have ht' := zero_lt_one.trans ht
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [Real.rpow_mul ht'.le,Real.rpow_two,sq]
  exact Real.rpow_le_rpow (mul_pos ht' (log_pos ht)).le
    (mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos ht']) ht'.le) hp

theorem log_decay [Nontrivial X] (h : Law J) (hc : 0 < c) (g : logExpansion J c)
    {u : State X} (hu : Integrable (wave u)) :
    Tendsto (fun t => (t * log t) ^ ((finrank ℝ X:ℝ)/2) *
      maximumError J 2 (logHeat c * log t) (wave u) t) atTop (𝓝 0) := by
  obtain ⟨r,hr,hc'⟩ := g.bound hc
  have ha : 0 < logHeat c := by unfold logHeat coefficientInCycles; positivity
  obtain ⟨b,hb,hh⟩ := tail h (by norm_num : (0:ℝ) < 2) ha hr
  let p := (finrank ℝ X:ℝ)/2
  have hi := (log_inside h hc g hr hc').const_mul ‖u‖
  have he := (polynomial_log p (by unfold p; positivity) hb).const_mul (2 * (∫ ξ, ‖wave u ξ‖))
  have hz := hi.add he
  simp only [mul_zero,add_zero] at hz
  apply squeeze_zero' _ _ hz
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    have ht' := zero_lt_one.trans ht
    exact mul_nonneg (Real.rpow_nonneg (mul_pos ht' (log_pos ht)).le p)
      (diff_norm h 2 (mul_pos ha (log_pos ht)) hu ht'.le).1
  filter_upwards [eventually_gt_atTop (exp 1)] with t ht
  have ht' := (one_lt_exp_iff.mpr one_pos).trans ht
  have hp := zero_lt_one.trans ht'
  have hl : 1 < log t := (lt_log_iff_exp_lt hp).mpr ht
  have htA := mul_pos ha (log_pos ht')
  have hh' : TailBound J 2 (logHeat c * log t) r b := fun ξ hξ =>
    ⟨(hh ξ hξ).1,(hh ξ hξ).2.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right ha.le hl.le) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have ha' := (diff_norm h 2 htA hu hp.le).2.trans (gap_bound h htA hh' hp.le hu (wave_bound u))
  refine (mul_le_mul_of_nonneg_left ha'
    (Real.rpow_nonneg (mul_pos hp (log_pos ht')).le p)).trans_eq ?_
  unfold p
  ring

#print axioms log_decay

end NonLocalLib.Application.A7.Fifth
