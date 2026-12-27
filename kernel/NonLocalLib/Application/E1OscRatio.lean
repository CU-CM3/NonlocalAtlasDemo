module

public import NonLocalLib.Application.E1OscFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Uniform control of the inhomogeneous factor at every step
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

theorem prefix_bound (f : ℕ → ℝ) (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ n, f i ≤ M := by
  induction n with
  | zero =>
    refine ⟨max 1 (f 0),le_max_left _ _,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    exact le_max_right _ _
  | succ n ih =>
    obtain ⟨M,hM,hm⟩ := ih
    refine ⟨max M (f (n+1)),hM.trans (le_max_left _ _),fun i hi => ?_⟩
    rcases hi.eq_or_lt with h|h
    · rw [h]; exact le_max_right _ _
    exact (hm i (Nat.le_of_lt_succ h)).trans (le_max_left _ _)

theorem bend_budget (hn : 0 < N) (hp : 0 < p) (hγ : 0 < γ) (D : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i : ℕ, (scale D i ^ 2)^(p-1) ≤ M * bend N p i ^ γ := by
  have ht := (tendsto_rpow_atTop (mul_pos (div_pos hp hn) hγ)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))
  obtain ⟨n,hh⟩ := eventually_atTop.mp
    (ht.eventually (eventually_ge_atTop (((2:ℝ)^2)^(p-1))))
  obtain ⟨M,hM,hf⟩ := prefix_bound (fun i => (scale D i ^ 2)^(p-1) / bend N p i ^ γ) n
  refine ⟨M,hM,?_⟩
  intro i
  induction i with
  | zero =>
    exact (div_le_iff₀ (rpow_pos_of_pos (zero_lt_one.trans_le (bend_ge hn hp 0)) _)).mp
      (hf 0 (Nat.zero_le _))
  | succ i ih =>
    have hv := zero_lt_one.trans_le (bend_ge hn hp i)
    rcases le_or_gt n i with hi|hi
    · have h₀ := hh i hi
      simp only [Function.comp_apply] at h₀
      rw [rpow_mul (by positivity)] at h₀
      rw [scale_next,mul_pow,mul_rpow (by positivity) (by positivity),bend,
        mul_rpow hv.le (by positivity),← mul_assoc,mul_comm (_*_) _]
      exact mul_le_mul h₀ ih (by positivity) (by positivity)
    exact (div_le_iff₀ (rpow_pos_of_pos (zero_lt_one.trans_le (bend_ge hn hp (i+1))) _)).mp
      (hf (i+1) hi)

end NonLocalLib.Application.E1.Osc
