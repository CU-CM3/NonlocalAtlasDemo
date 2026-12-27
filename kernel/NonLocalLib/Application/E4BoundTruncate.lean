module

public import NonLocalLib.Application.E4BoundSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Superlevel counts and truncated moments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w f v : X → ℝ}
variable {S T : Set X}

def excess (t : ℝ) (v : X → ℝ) (x : X) := max (v x - t) 0

def pth (p : ℝ) (v : X → ℝ) (x : X) := |v x|^p

omit [MeasurableSpace X] in
theorem exc_nn (v : X → ℝ) (t : ℝ) (x : X) : 0 ≤ excess t v x := le_max_right _ _

omit [MeasurableSpace X] in
theorem exc_zero {x : X} (hx : v x ≤ t) : excess t v x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)

omit [MeasurableSpace X] in
theorem exc_lt {x : X} (hx : excess t v x ≠ 0) : t < v x :=
  lt_of_not_ge fun h => hx (exc_zero h)

omit [MeasurableSpace X] in
theorem exc_le (ht : 0 ≤ t) (v : X → ℝ) (x : X) : excess t v x ≤ |v x| :=
  max_le ((sub_le_self _ ht).trans (le_abs_self _)) (abs_nonneg _)

theorem exc_meas (hv : Measurable v) (t : ℝ) : Measurable (excess t v) := by
  unfold excess
  fun_prop

omit [MeasurableSpace X] in
theorem pth_nn (p : ℝ) (v : X → ℝ) (x : X) : 0 ≤ pth p v x := rpow_nonneg (abs_nonneg _) _

theorem pth_meas (hv : Measurable v) (p : ℝ) : Measurable (pth p v) := by
  unfold pth
  fun_prop

theorem exc_int (hp : 0 < p) (hv : Measurable v) (hi : Integrable (pth p v) ν) (ht : 0 ≤ t) :
    Integrable (pth p (excess t v)) ν := by
  apply hi.mono_nonneg (pth_meas (exc_meas hv _) _).aestronglyMeasurable
    (Eventually.of_forall (pth_nn _ _))
  filter_upwards with x
  rw [pth,pth,abs_of_nonneg (exc_nn _ _ _)]
  exact rpow_le_rpow (exc_nn _ _ _) (exc_le ht v _) hp.le

theorem count_le [IsFiniteMeasure ν] (hv : Measurable v)
    (hf : Integrable f ν) (hn : ∀ x, 0 ≤ f x)
    (h : ∀ x, t < v x → a ≤ f x) :
    count ν v t * a ≤ ∫ x, f x ∂ν := by
  have h₁ := upper_meas hv t
  have hi : Integrable ((upper v t).indicator fun _ => a) ν :=
    (integrable_const _).indicator h₁
  rw [count,← smul_eq_mul,← setIntegral_const,← integral_indicator h₁]
  apply integral_mono hi hf
  intro x
  by_cases hx : x ∈ upper v t
  · rw [indicator_of_mem hx]
    exact h x hx
  rw [indicator_of_notMem hx]
  exact hn x

theorem count_step [IsFiniteMeasure ν] (hp : 0 < p) (hv : Measurable v)
    (hi : Integrable (pth p v) ν) (ht : 0 ≤ t) (hd : 0 < d) :
    count ν v (t+d) * d^p ≤ ∫ x, pth p (excess t v) x ∂ν := by
  apply count_le hv (exc_int hp hv hi ht) (pth_nn _ _)
  intro x hx
  rw [pth,abs_of_nonneg (exc_nn _ _ _)]
  exact rpow_le_rpow hd.le ((show d ≤ v x-t by linarith).trans (le_max_left _ _)) hp.le

end NonLocalLib.Application.E4.Bound
