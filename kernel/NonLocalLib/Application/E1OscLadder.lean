module

public import NonLocalLib.Application.E1OscFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Increasing interior radii for the first-moment estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

def inner (R : ℝ) (i : ℕ) := 3*R/2 - R/(2*2^i)

theorem inner_start (R : ℝ) : inner R 0 = R := by simp [inner];ring

theorem inner_ge (hR : 0 < R) (i : ℕ) : R ≤ inner R i := by
  have h : R/(2*2^i) ≤ R/2 := div_le_div_of_nonneg_left hR.le
    (by norm_num) (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one_le_two))
  unfold inner
  linarith

theorem inner_le (hR : 0 < R) (i : ℕ) : inner R i ≤ 3*R/2 :=
  sub_le_self _ (by positivity)

theorem inner_gap (R : ℝ) (i : ℕ) :
    inner R (i+1) - inner R i = R / (4 * 2^i) := by
  unfold inner
  rw [pow_succ]
  ring

theorem inner_step (hR : 0 < R) (hD : 32 ≤ D) (i : ℕ) :
    1/2 ≤ inner R i / inner R (i+1) ∧ inner R i / inner R (i+1) < 1 ∧
    4/(1-inner R i / inner R (i+1)) ≤ scale D i := by
  have h := hR.trans_le (inner_ge hR (i+1))
  have ht : inner R i < inner R (i+1) :=
    sub_pos.mp (by rw [inner_gap];positivity)
  have hh := (div_lt_one h).mpr ht
  refine ⟨(le_div_iff₀ h).mpr (by linarith [inner_ge hR i,inner_le hR (i+1)]),hh,?_⟩
  rw [div_le_iff₀ (sub_pos.mpr hh),(show 1-inner R i/inner R (i+1) =
      (inner R (i+1)-inner R i)/inner R (i+1) by rw [sub_div,div_self h.ne'])]
  rw [inner_gap,mul_div_assoc',le_div_iff₀ h,scale]
  have he : D * 2^i * (R/(4*2^i)) = D*R/4 := by field_simp
  rw [he]
  nlinarith [inner_le hR (i+1)]

end NonLocalLib.Application.E1.Osc
