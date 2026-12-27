module

public import NonLocalLib.Application.F1EndpointRoof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pass to the full Lq norm of a deviation above the median
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {b₀ : ℝ}
variable {u : ℕ → ℝ}
open Finset

def increment (u : ℕ → ℝ) (i : ℕ) := u (i+1)-u i

theorem increments (h : Monotone u) (k : ℕ) : 0 ≤ increment u k :=
  sub_nonneg.mpr (h (Nat.le_succ k))

theorem increments_sum (u : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, increment u k = u n-u 0 := sum_range_sub u n

theorem Levels.recover (h : Levels μ f u) (hf : Measurable f)
    (hp : 1 ≤ p) (hp' : p ≤ 2) (ht : 0 < θ) (hl : θ ≤ 1) (hc : 0 ≤ c)
    (e : ∀ n, ∑ i ∈ range n, cost (increment u) θ p i ≤ c) :
    Integrable (above (p/θ) (u 0) f) μ ∧
      (∫ x, above (p/θ) (u 0) f x ∂μ)^θ ≤ charge θ p * (geometric * c) := by
  have hq : 0 < p/θ := div_pos (zero_lt_one.trans_le hp) ht
  let g := above (p/θ) (u 0) f
  have j := h.integral hf hq
  have v := h.cover hf
  have nn : ∀ᵐ x ∂μ, 0 ≤ g x := Eventually.of_forall (above_nn _ _ _)
  have k := zero_lt_one.trans_le geom_one
  have w := charge_pos ht p
  have l (n : ℕ) :
      (∫ x in {x | f x ≤ u n}, g x ∂μ) ≤ (charge θ p * (geometric * c))^θ⁻¹ := by
    have hi := critical_sum (increments h.mono) hp hp' ht hl n
    simp_rw [increments_sum] at hi
    apply (Real.rpow_le_rpow_iff (integral_nonneg (above_nn _ _ _)) (by positivity) ht).mp
    rw [Real.rpow_inv_rpow (by positivity) ht.ne']
    exact (Real.rpow_le_rpow (integral_nonneg (above_nn _ _ _)) (j n).2 ht.le).trans
      (hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e n) k.le) w.le))
  have m := v.integrable_of_integral_bounded_of_nonneg_ae _ (fun n => (j n).1) nn
    (Eventually.of_forall l)
  have m₀ := le_of_tendsto (v.integral_tendsto_of_countably_generated m) (Eventually.of_forall l)
  exact ⟨m,(Real.rpow_le_rpow (integral_nonneg (above_nn _ _ _)) m₀ ht.le).trans_eq
    (Real.rpow_inv_rpow (by positivity) ht.ne')⟩

end NonLocalLib.Application.F1.Endpoint
