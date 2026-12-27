module

public import NonLocalLib.Application.E3ExcessIntegration
public import NonLocalLib.Application.E3ExcessMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Recover an intermediate radius by endpoint and integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

variable {Y₀ : ℝ → ℝ}

def mixed (Y : ℝ → ℝ) (a r R : ℝ) :=
  (r/R)^a * Y R + ∫ t in r..R, densityAt Y a r t

theorem recover (hr : 0 < r) (hr' : r ≤ R) (hW : 0 < W) (ha : 0 < a)
    (hm : Measurable Y₀)
    (hb : ∀ t ∈ Icc r R, 0 ≤ Y₀ t ∧ Y₀ t ≤ W*Y₀ R)
    (hc : ∀ t ∈ Icc r R, Y₀ r ≤ W*Y₀ t) :
    IntervalIntegrable (densityAt Y₀ a r) volume r R ∧ Y₀ r ≤ 2*W*2^a*mixed Y₀ a r R := by
  have hR := hr.trans_le hr'
  have hi := density_integrable hr hr' ha hm hb
  have ht : 0 ≤ (r/R)^a*Y₀ R := mul_nonneg (by positivity) (hb R ⟨hr',le_rfl⟩).1
  refine ⟨hi,?_⟩
  rcases le_total (2*r) R with h|h
  · have he := integrate_window hr h hW ha (fun _ h => (hb _ h).1)
      (fun t ht => hc t ⟨ht.1,ht.2.trans h⟩) hi
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) (by positivity))
  have hn : 0 ≤ ∫ t in r..R, densityAt Y₀ a r t :=
    intervalIntegral.integral_nonneg hr' (fun t h =>
      weight_pos hr (hr.trans_le h.1) (hb t h).1 a)
  have he := local_weight hr hr' h hW ha (hb R ⟨hr',le_rfl⟩).1 (hc R ⟨hr',le_rfl⟩)
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hW.le one_le_two) (by positivity))
    (le_add_of_nonneg_right hn) ht (by positivity))

end NonLocalLib.Application.E3.Excess
