module

public import NonLocalLib.Application.E4BoundBoth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The two source regimes including infinity and the L1 endpoint
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

def Allowed (N σ : ℝ) (Q : ℝ≥0∞) : Prop :=
  if σ ≤ N then ENNReal.ofReal (N/σ) < Q else 1 ≤ Q

theorem Allowed.bounds {Q : ℝ≥0∞} (hq : Allowed N σ Q) (hn : 0 < N) (hs : 0 < σ) :
    1 ≤ Q ∧ N*reciprocal Q < σ := by
  unfold Allowed at hq
  split at hq
  next h =>
    have h₀ : 1 ≤ Q := le_trans
      (by simpa using ENNReal.ofReal_le_ofReal ((one_le_div hs).mpr h)) hq.le
    refine ⟨h₀,?_⟩
    by_cases he : Q = ∞
    · simpa [he,reciprocal] using hs
    have hq' := (ENNReal.ofReal_lt_iff_lt_toReal (div_pos hn hs).le he).mp hq
    have hv := ENNReal.toReal_pos (zero_lt_one.trans_le h₀).ne' he
    rw [reciprocal,← mul_div_assoc,mul_one,div_lt_iff₀ hv,mul_comm σ]
    exact (div_lt_iff₀ hs).mp hq'
  next h =>
    exact ⟨hq,(mul_le_of_le_one_right hn.le (reciprocal_le hq)).trans_lt (lt_of_not_ge h)⟩

theorem choose_multiplier (hp : 0 < p) (D Z N : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ 2*(D^Z)^N*D^p ≤ C^p :=
  ((eventually_ge_atTop 1).and
    ((tendsto_rpow_atTop hp).eventually (eventually_ge_atTop _))).exists

end NonLocalLib.Application.E4.Bound
