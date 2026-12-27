module

public import NonLocalLib.Application.E2HarnackOpposite
public import NonLocalLib.Application.E1OscIntegrableBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Constants and growth in the shrinking-ball argument
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Harnack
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

open E3.Excess
theorem choose_growth (hp : 1 < p) (hN : 0 ≤ N) (hZ : 1 ≤ Z) (hU : 0 < U) :
    ∃ G P : ℝ, 1 < G ∧ 1 ≤ P ∧ jump N p Z ≤ G^(p-1) ∧ G*2^N ≤ U*P^(p-1) := by
  obtain ⟨G,hG,hg⟩ := pick_power hp (jump N p Z)
  obtain ⟨P,hP,hp'⟩ := pick_power hp (G*2^N/U)
  refine ⟨G,P,?_,hP,hg,?_⟩
  · by_contra! he
    rw [le_antisymm he hG,one_rpow] at hg
    exact (jump_gt hN (zero_lt_one.trans hp) hZ).not_ge hg
  rw [mul_comm U]
  exact (div_le_iff₀ hU).mp hp'

theorem power_step (hG : 1 < G) (hg : jump N p Z ≤ G^(p-1))
    (hP : 1 ≤ P) (hH : 0 < H) (i : ℕ) :
    (jump N p Z)^i * P^(p-1) * H^(p-1) ≤ (G^i*(P*H))^(p-1) := by
  have hG' := zero_lt_one.trans hG
  have hP' := zero_lt_one.trans_le hP
  have hj : 0 ≤ jump N p Z := by unfold jump;positivity
  rw [mul_rpow (by positivity : 0 ≤ G^i) (by positivity),mul_rpow hP'.le hH.le,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ hj hg i).trans_eq ?_) (by positivity)) (by positivity)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ,ih,mul_rpow (by positivity) hG'.le]

end NonLocalLib.Application.E2.Harnack
