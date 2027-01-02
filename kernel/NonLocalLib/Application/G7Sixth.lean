module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Bandwidth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · An admissible bandwidth, equal to n^(-1/6) for positive n
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

def power (n : ℕ) := if n = 0 then 1 else (n:ℝ)^(-(1/6:ℝ))

theorem exponent {n : ℕ} (hn : 0 < n) :
    n*power n^5 = (n:ℝ)^(1/6:ℝ) := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [power,ite_eq_right hn.ne',← Real.rpow_mul_natCast hp.le]
  calc
    _ = (n:ℝ)^(1:ℝ) * (n:ℝ)^(-(1/6:ℝ)*(↑(5:ℕ):ℝ)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

theorem admissible : Regime power := by
  have hs : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hu : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨?_,?_,?_⟩
  · intro n
    unfold power
    split
    · exact zero_lt_one
    exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero ‹n ≠ 0›) _
  · refine ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/6 by norm_num)).comp hu).congr' ?_
    filter_upwards [hs] with n hn
    simp [power,hn.ne']
  have hl : Tendsto (fun n : ℕ => log n / (n:ℝ)^(1/6:ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).tendsto_div_nhds_zero.comp hu,?_⟩
    filter_upwards [hs,log_up.eventually (eventually_gt_atTop 0)] with n hn hp
    exact div_pos hp (Real.rpow_pos_of_pos (by positivity) _)
  refine (tendsto_inv_nhdsGT_zero.comp hl).congr' ?_
  filter_upwards [hs] with n hn
  simp only [Function.comp_apply,inv_div,exponent hn]

end NonLocalLib.Application.G7.Endpoint
