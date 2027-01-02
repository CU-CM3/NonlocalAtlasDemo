module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Bandwidth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · The proposed probability lower bound tends to one
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

def lower (n : ℕ) (h C δ : ℝ) := 1 - exp (-(δ*n*h^5)+C*log n)

theorem lower_one {w : ℕ → ℝ} (H : Regime w) (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => lower n (w n) C δ) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => -(δ*n*w n^5)+C*log n) atTop atBot := by
    have h : Tendsto (fun n : ℕ => -log n) atTop atBot := tendsto_neg_atTop_atBot.comp log_up
    apply tendsto_atBot_mono' atTop _ h
    filter_upwards [log_up.eventually (eventually_gt_atTop 0),
      H.grows.eventually (eventually_ge_atTop ((C+1)/δ))] with n hn he
    have hb := (div_le_iff₀ hd).mp he
    rw [div_mul_eq_mul_div] at hb
    linarith [(le_div_iff₀ hn).mp hb]
  simpa [lower] using (tendsto_const_nhds (x:=(1:ℝ))).sub (Real.tendsto_exp_atBot.comp ht)

theorem inverse_zero : Tendsto (fun n : ℕ => 1/(n:ℝ)^2) atTop (𝓝 0) :=
  by
    have he : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [sq] using (he.atTop_mul_atTop₀ he).const_div_atTop 1

end NonLocalLib.Application.G7.Endpoint
