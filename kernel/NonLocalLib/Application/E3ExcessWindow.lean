module

public import NonLocalLib.Application.E3ExcessPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The positive weight on a doubled radius interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

variable {Y₀ : ℝ → ℝ}

def densityAt (Y : ℝ → ℝ) (a r t : ℝ) := (r/t)^a * Y t / t

theorem weight_pos (hr : 0 < r) (ht : 0 < t) (h : 0 ≤ Y₀ t) (a : ℝ) :
    0 ≤ densityAt Y₀ a r t := by unfold densityAt;positivity

theorem local_weight (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 2*r)
    (hW : 0 < W) (ha : 0 < a) (hY : 0 ≤ Y₀ t) (h : Y₀ r ≤ W*Y₀ t) :
    Y₀ r ≤ W*2^a*((r/t)^a*Y₀ t) := by
  have ht' := hr.trans_le hrt
  have hh : 1 ≤ 2*(r/t) := by rw [← mul_div_assoc,one_le_div ht'];exact ht
  have h' := one_le_rpow hh ha.le
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)] at h'
  exact h.trans ((le_mul_of_one_le_left (by positivity : 0 ≤ W*Y₀ t) h').trans_eq (by ring))

theorem window_bound (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 2*r)
    (hW : 0 < W) (ha : 0 < a) (hY : 0 ≤ Y₀ t) (h : Y₀ r ≤ W*Y₀ t) :
    Y₀ r / r ≤ (2*W*2^a) * densityAt Y₀ a r t := by
  have ht' := hr.trans_le hrt
  have h₀ := local_weight hr hrt ht hW ha hY h
  have hn := weight_pos hr ht' hY a
  have he : (r/t)^a*Y₀ t = t*densityAt Y₀ a r t := by
    unfold densityAt
    rw [mul_div_cancel₀ _ ht'.ne']
  rw [he] at h₀
  apply (div_le_iff₀ hr).mpr
  refine h₀.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hn)
    (by positivity)).trans_eq ?_)
  ring

end NonLocalLib.Application.E3.Excess
