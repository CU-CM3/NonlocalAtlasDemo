module

public import NonLocalLib.Application.E4ForceTruncate
public import NonLocalLib.Application.E4GainGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A single signed test for both tails of the error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
def saturate (t d x : ℝ) := limitAt t d x - limitAt t d (-x)

theorem sat_zero (hd : 0 < d) (hx : |x| ≤ t) : saturate t d x = 0 := by
  rw [saturate,limit_zero hd ((le_abs_self _).trans hx),
    limit_zero hd ((neg_le_abs _).trans hx),sub_self]

theorem sat_top (hd : 0 < d) (x t : ℝ) : |saturate t d x| ≤ d := by
  rw [saturate,abs_le]
  constructor <;> linarith [limit_pos hd t x,limit_pos hd t (-x),
    limit_top t d x,limit_top t d (-x)]

theorem sat_full (ht : 0 ≤ t) (hd : 0 < d) (hx : t+d < |x|) : |saturate t d x| = d := by
  unfold saturate
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx
    rw [limit_sat hx.le,limit_zero hd (by linarith : -x ≤ t),sub_zero,abs_of_pos hd]
  rw [abs_of_nonpos h] at hx
  rw [limit_zero hd (h.trans ht),limit_sat hx.le,zero_sub,abs_neg,abs_of_pos hd]

theorem sat_mono (t d : ℝ) : Monotone (saturate t d) :=
  fun _ _ h => sub_le_sub (limit_pair t d h).1 (limit_pair t d (neg_le_neg h)).1

theorem sat_lip (t d x y : ℝ) : |saturate t d x - saturate t d y| ≤ 2*|x-y| := by
  rw [saturate,saturate,sub_sub_sub_comm,two_mul]
  have h := limit_lip t d (-x) (-y)
  rw [neg_sub_neg,abs_sub_comm y] at h
  exact (abs_sub _ _).trans (add_le_add (limit_lip _ _ _ _) h)

theorem sat_gap (hp : 2 ≤ p) (he : a-b = x-y) (t d : ℝ) :
    |saturate t d x-saturate t d y|^p ≤
      (2^(p-1)*2^(p-1))*((pressure (p-1) a-pressure (p-1) b)*
        (saturate t d x-saturate t d y)) := by
  have hp' : 1 < p := by linarith
  have h₀ := (pressure_strict (sub_pos.mpr hp')).monotone
  have h₁ : 0 ≤ (pressure (p-1) a-pressure (p-1) b)*(saturate t d x-saturate t d y) := by
    rcases le_total a b with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h₀ h))
        (sub_nonpos.mpr (sat_mono t d (by linarith)))
    exact mul_nonneg (sub_nonneg.mpr (h₀ h)) (sub_nonneg.mpr (sat_mono t d (by linarith)))
  have hi := Gain.gap_power (m := p-1) (by linarith) a b
  rw [he] at hi
  have h₂ := rpow_le_rpow (abs_nonneg _) (sat_lip t d x y) (sub_nonneg.mpr hp'.le)
  rw [mul_rpow two_pos.le (abs_nonneg _)] at h₂
  rw [split_power hp' (abs_nonneg _),← abs_of_nonneg h₁,abs_mul]
  refine (mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
    (abs_nonneg _)).trans_eq ?_
  ring

end NonLocalLib.Application.E4.Force
