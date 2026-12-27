module

public import NonLocalLib.Application.E4BoundCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Layer thickness and the strict integrability threshold
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

def massRatio (N : ℝ) := (2:ℝ)^(-N)

def jumpRatio (N p σ : ℝ) := (2:ℝ)^((N-σ)/p)

def seriesRatio (N p σ b : ℝ) := massRatio N ^ (1-b) * jumpRatio N p σ

theorem mass_pos (N : ℝ) : 0 < massRatio N := by unfold massRatio; positivity

theorem mass_lt (hn : 0 < N) : massRatio N < 1 :=
  rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hn)

theorem jump_pos (N p σ : ℝ) : 0 < jumpRatio N p σ := by unfold jumpRatio; positivity

theorem series_pos (N p σ b : ℝ) : 0 < seriesRatio N p σ b :=
  mul_pos (rpow_pos_of_pos (mass_pos _) _) (jump_pos _ _ _)

theorem series_lt (hn : 0 < N) (hp : 1 < p) (hb : b ≤ 1)
    (hg : N*b < σ) : seriesRatio N p σ b < 1 := by
  unfold seriesRatio massRatio jumpRatio
  rw [← rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← rpow_add (by norm_num : (0:ℝ) < 2)]
  apply rpow_lt_one_of_one_lt_of_neg one_lt_two
  have hp' := zero_lt_one.trans hp
  rw [add_comm,show ∀ u v : ℝ, u+v < 0 ↔ u < -v from fun _ _ => by constructor <;> intro ht <;> linarith,div_lt_iff₀ hp']
  have h := mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr hb)) (sub_nonneg.mpr hp.le)
  linarith

theorem ratio_identity (hp : 0 < p) (N σ : ℝ) :
    (1/2:ℝ)^σ = massRatio N * (jumpRatio N p σ)^p := by
  unfold massRatio jumpRatio
  rw [one_div,inv_rpow (by norm_num : (0:ℝ) ≤ 2),← rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),div_mul_cancel₀ _ hp.ne',
    ← rpow_add (by norm_num : (0:ℝ) < 2)]
  ring_nf

def levels (V q : ℝ) (i : ℕ) := ∑ j ∈ Finset.range i, V*q^j

theorem levels_zero (V q : ℝ) : levels V q 0 = 0 := by simp [levels]

theorem levels_next (V q : ℝ) (i : ℕ) :
    levels V q (i+1) = levels V q i + V*q^i := by
  simp [levels,Finset.sum_range_succ]

theorem levels_mono (hV : 0 < V) (hq : 0 < q) : Monotone (levels V q) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [levels_next]
  exact le_add_of_nonneg_right (by positivity)

theorem cost_at (hm : 0 < m) (N p σ b F V : ℝ) (i : ℕ) :
    F * (m*(massRatio N)^i)^(1-b) * (V*jumpRatio N p σ ^ i) =
      F * m^(1-b) * V * seriesRatio N p σ b ^ i := by
  have h := mass_pos N
  rw [mul_rpow hm.le (by positivity),← rpow_natCast_mul h.le, mul_comm (i:ℝ),
    rpow_mul_natCast h.le,seriesRatio,mul_pow]
  ring

end NonLocalLib.Application.E4.Bound
