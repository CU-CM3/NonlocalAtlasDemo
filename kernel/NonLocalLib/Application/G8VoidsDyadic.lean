module

public import NonLocalLib.Application.G8VoidsScales
public import NonLocalLib.Application.G8VoidsChance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost sure holes at all sufficiently large dyadic sample sizes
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

theorem Sample.dyadic (h : Sample P μ Z) (hg : Growth μ d K) (hd : d ≠ 0)
    (hK : 0 < K) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, uncovered μ Z (2^k) (rad d K k) ω ≠ 0 := by
  let S (k : ℕ) := {ω | uncovered μ Z (2^k) (rad d K k) ω = 0}
  have hm : Summable (fun k => P.real (S k)) := by
    apply Summable.of_norm_bounded_eventually (geometric.mul_left ((2:ℝ)^d*c₀))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [small.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      eventually_gt_atTop 0] with k he hk
    have hl : K * rad d K k ^ d ≤ 1/2 := by
      rw [rad_pow hd hK,mul_div_cancel₀ _ hK.ne']
      exact le_of_lt he
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact (h.coverage hg (rad_pos hK hk) hl (2^k)).trans_eq (chance_eq hd hK k)
  have he : ∑' k, P (S k) ≠ ⊤ := by
    have hf := hm.tsum_ofReal_ne_top
    simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top P _)] using hf
  exact ae_eventually_notMem (μ := P) (s := S) he

theorem blocks : Tendsto (fun n => Nat.log 2 n + 1) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop ((2:ℕ)^k)] with n hn
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)

#print axioms Sample.dyadic

end NonLocalLib.Application.G8.Voids
