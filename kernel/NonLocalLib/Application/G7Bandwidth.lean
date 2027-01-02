module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Counts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · The bandwidth condition at d = 1 controls both limits
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

structure Regime (h : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < h n
  shrinks : Tendsto h atTop (𝓝 0)
  grows : Tendsto (fun n : ℕ => n*h n^5 / log n) atTop atTop

variable {h : ℕ → ℝ}

theorem small (H : Regime h) : ∀ᶠ n in atTop, h n ≤ 1 :=
  H.shrinks.eventually (ge_mem_nhds zero_lt_one)

theorem log_up : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem fourth (H : Regime h) : Tendsto (fun n : ℕ => n*h n^4) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (H.grows.atTop_mul_atTop₀ log_up)
  filter_upwards [small H,log_up.eventually (eventually_gt_atTop 0)] with n hn hl
  rw [div_mul_cancel₀ _ hl.ne']
  exact mul_le_mul_of_nonneg_left (by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hn) (Nat.cast_nonneg _)

theorem error_zero (H : Regime h) : Tendsto (fun n => error n (h n)) atTop (𝓝 0) := by
  simpa [error] using ((tendsto_sqrt_atTop.comp (fourth H)).const_div_atTop 768).add H.shrinks

def ready (n : ℕ) (h : ℝ) : Prop :=
  0 < h ∧ h ≤ 1 ∧ 14 ≤ (n:ℝ) ∧ 1 ≤ log n ∧ 16777216 * log n ≤ n*h^5

theorem prepared (H : Regime h) : ∀ᶠ n in atTop, ready n (h n) := by
  filter_upwards [small H,H.grows.eventually (eventually_ge_atTop 16777216),
    log_up.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 14)]
    with n ht hg hl hn
  exact ⟨H.positive n,ht,hn,hl,(le_div_iff₀ (by linarith : 0 < log n)).mp hg⟩

end NonLocalLib.Application.G7.Endpoint
