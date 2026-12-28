module

public import NonLocalLib.Application.G8VoidsDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation between blocks at the logarithmic scale in (83)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [MetricSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {r R A : ℝ} {n : ℕ} {x y : E}

variable {d : ℕ} {K : ℝ}

def scale (d n : ℕ) : ℝ := (log n / (n:ℝ)) ^ (d:ℝ)⁻¹

def factor (d : ℕ) (K : ℝ) : ℝ := (1 / (16*K)) ^ (d:ℝ)⁻¹

theorem factor_pos (d : ℕ) (hK : 0 < K) : 0 < factor d K :=
  rpow_pos_of_pos (by positivity) _

theorem interp (hK : 0 < K) (hn : 0 < n) :
    factor d K * scale d n ≤ rad d K (Nat.log 2 n + 1) := by
  let k := Nat.log 2 n + 1
  have hlo : (2:ℝ)^k ≤ 2 * (n:ℝ) := by
    have hl := Nat.pow_log_le_self 2 hn.ne'
    dsimp [k]
    rw [pow_succ,mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left 2 hl)
  have hhi : (n:ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hpos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlog := log_le_log (by positivity) hhi
  rw [log_pow] at hlog
  have hlog' := log_nonneg hpos
  rw [factor,scale,← mul_rpow (by positivity) (by positivity),rad]
  apply rpow_le_rpow (by positivity) _ (by positivity)
  change 1/(16*K)*(log n/n) ≤ fraction k / K
  rw [fraction,c₀]
  have he := (mul_le_mul_of_nonneg_left hlo hlog').trans
    (mul_le_mul_of_nonneg_right hlog (by positivity))
  field_simp
  linarith only [he]

theorem Sample.all_sizes (h : Sample P μ Z) (hg : Growth μ d K) (hd : d ≠ 0)
    (hK : 0 < K) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∃ N r, n ≤ N ∧ factor d K * scale d n ≤ r ∧ uncovered μ Z N r ω ≠ 0 := by
  filter_upwards [h.dyadic hg hd hK] with ω hw
  filter_upwards [eventually_gt_atTop 0,blocks.eventually hw] with n hn he
  exact ⟨_,_,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le,interp hK hn,he⟩

end NonLocalLib.Application.G8.Voids
