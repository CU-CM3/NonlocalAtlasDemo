module

public import NonLocalLib.Application.F1EndpointConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted inequality for partial sums of height increments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {u : ℕ → ℝ}
open Finset
variable {w v : ℕ → ℝ}

def cost (v : ℕ → ℝ) (θ p : ℝ) (k : ℕ) := mass k^θ * (v k)^p

theorem cost_nn (hv : ∀ i, 0 ≤ v i) (θ p : ℝ) (k : ℕ) : 0 ≤ cost v θ p k :=
  mul_nonneg (Real.rpow_nonneg (mass_pos _).le _) (Real.rpow_nonneg (hv _) _)

theorem transfer (hp : p ≤ 2) (ht : 0 ≤ θ) (hk : k ≤ n) (hx : 0 ≤ x) :
    mass n^θ * (decay θ (n-k)*(x/decay θ (n-k))^p) ≤
      mass k^θ * x^p * decay θ (n-k) := by
  have d := decay_pos θ (n-k)
  have e : mass n^θ = mass k^θ * decay θ (n-k)^2 := by
    rw [decay_sq,← Real.mul_rpow (mass_pos _).le (mass_pos _).le]
    unfold mass
    rw [← pow_add,Nat.add_sub_of_le hk]
  have a := Real.rpow_le_rpow_of_exponent_ge d (decay_le ht _) hp
  rw [Real.rpow_two] at a
  have j := Real.rpow_pos_of_pos (mass_pos k) θ
  have m := Real.rpow_nonneg hx p
  rw [e,Real.div_rpow hx d.le]
  have dn : 0 < decay θ (n-k)^p := by positivity
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ dn]
  linarith [mul_le_mul_of_nonneg_right a
    (show 0 ≤ mass k^θ * x^p * decay θ (n-k) by positivity)]

theorem hardy_power (hv : ∀ i, 0 ≤ v i) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (ht : 0 < θ) (hl : θ ≤ 1) (n : ℕ) :
    mass n^θ * (∑ k ∈ range (n+1), v k)^p ≤
      (geometric/θ)^(p-1) * average (cost v θ p) θ n := by
  let a (k : ℕ) := decay θ (n-k)
  have ha (k) : 0 < a k := decay_pos _ _
  have e := convex_sum (v := fun k => v k/a k) hp (fun i => (ha i).le)
    (fun i => div_nonneg (hv _) (ha i).le) (n+1)
  simp_rw [mul_div_cancel₀ _ (ha _).ne'] at e
  have q := Real.rpow_pos_of_pos (mass_pos n) θ
  refine (mul_le_mul_of_nonneg_left e q.le).trans ?_
  rw [mul_left_comm,mul_sum]
  have z (i) : 0 ≤ a i * (v i/a i)^p :=
    mul_nonneg (ha _).le (Real.rpow_nonneg (div_nonneg (hv _) (ha _).le) _)
  apply mul_le_mul _ _ (sum_nonneg (fun i _ => mul_nonneg q.le (z i)))
    (Real.rpow_nonneg (div_nonneg (zero_le_one.trans geom_one) ht.le) _)
  · exact Real.rpow_le_rpow (sum_nonneg fun i _ => (ha i).le)
      (geometric_reverse ht hl n) (sub_nonneg.mpr hp)
  · exact sum_le_sum fun i hi => transfer hp' ht.le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (hv i)

end NonLocalLib.Application.F1.Endpoint
