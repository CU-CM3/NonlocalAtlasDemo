module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E3 · Scalar estimates on shrinking balls

Kuusi, Mingione and Sire, arXiv:1406.7432v1 (2014), pp. 6–9,
17–18 and 33–42. Index decreasing geometric radii by natural numbers.
The actual comparison inequalities for solutions are kept as inputs.
-/

public section
namespace NonLocalLib.Application.E3Scales
open Finset Filter Topology

-- claim: E3-t1-2@1
/-- Use summable control of successive average differences to obtain
a precise value and bound it from the first average. B is the upper
bound on the initial average oscillation plus tail and potential
contribution. Control of arbitrary intermediate radii is explicit.
The required excess summability is not derived from the PDE here. -/
theorem precise_value {A E : ℕ → ℝ} {B : ℝ}
    (jump : ∀ n, |A (n+1) - A n| ≤ E n)
    (budget : ∀ n, ∑ k ∈ range n, E k ≤ B) :
    ∃ a, Tendsto A atTop (𝓝 a) ∧ |a| ≤ |A 0| + B ∧
      ∀ F : ℕ → ℝ, (∀ n, |F n - A n| ≤ E n) → Tendsto F atTop (𝓝 a) := by
  let d := fun n => A (n+1) - A n
  have hn (n : ℕ) := (abs_nonneg _).trans (jump n)
  have hs := summable_of_sum_range_le hn budget
  have hd : Summable (fun n => ‖d n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => by simpa [d, Real.norm_eq_abs] using jump n) hs
  have hsum := hd.of_norm.hasSum.tendsto_sum_nat.add_const (A 0)
  have he : (fun n => (∑ k ∈ range n, d k) + A 0) = A := by
    funext n
    simp only [d, Finset.sum_range_sub, sub_add_cancel]
  rw [he] at hsum
  refine ⟨_, hsum, ?_, ?_⟩
  · rw [add_comm (|A 0|)]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hd).trans
      ((hd.tsum_le_tsum (fun n => by simpa [d, Real.norm_eq_abs] using jump n) hs).trans
        (hs.tsum_le_of_sum_range_le budget))
  · intro F hf
    have hz : Tendsto (fun n => F n - A n) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hf n) hs.tendsto_atTop_zero
    simpa using hz.add hsum

#print axioms precise_value

-- claim: E3-t1-3@1
/-- Divergence branch for nonnegative data. Sum a lower-potential
increment bound along decreasing radii, with a summably bounded tail
error. Unbounded accumulated potential forces the averages to tend
to positive infinity. The bound on each increment and domination
of the smaller-ball infimum by the average are hypotheses. -/
theorem divergent {P E I A : ℕ → ℝ} {C D : ℝ} (hc : 0 < C)
    (step : ∀ n, P n ≤ C * (I (n+1) - I n) + E n)
    (tail : ∀ n, ∑ k ∈ range n, E k ≤ D) (ha : ∀ n, I n ≤ A n)
    (hp : Tendsto (fun n => ∑ k ∈ range n, P k) atTop atTop) :
    Tendsto A atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hp.eventually (eventually_ge_atTop (C * (b-I 0) + D))] with n hn
  have h := Finset.sum_le_sum (s := range n) (fun i _ => step i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub] at h
  apply le_trans _ (ha n)
  exact le_of_mul_le_mul_left (by linarith [tail n] : C*b ≤ C*I n) hc

#print axioms divergent

-- claim: E3-t1-4@1
/-- Geometric-scale excess summation. Absorb the contracted past
excess, sum the scale-wise measure terms and bound the endpoint
oscillation by telescoping adjacent averages. The one-step estimate,
convergence of the averages and passage to continuous radii are
separate inputs or obligations. -/
theorem excess_sum {A E F : ℕ → ℝ} {q W a : ℝ} (hq : q < 1)
    (he : ∀ n, 0 ≤ E n) (cost : ∀ n, ∑ i ∈ range n, F i ≤ W)
    (step : ∀ n, E (n+1) ≤ q * E n + F n)
    (jump : ∀ n, |A (n+1) - A n| ≤ E n) (lim : Tendsto A atTop (𝓝 a)) :
    Summable E ∧ (∑' n, E n) + |a-A 0| ≤ 2*((E 0 + W)/(1-q)) := by
  have hb (n : ℕ) : ∑ i ∈ range n, E i ≤ (E 0 + W)/(1-q) := by
    have h := Finset.sum_le_sum (s := range n) (fun i _ => step i)
    rw [sum_add_distrib, ← Finset.mul_sum] at h
    have ht := Finset.sum_range_sub E n
    rw [sum_sub_distrib] at ht
    rw [le_div_iff₀ (sub_pos.mpr hq)]
    linarith only [h, ht, cost n, he n]
  have hs := summable_of_sum_range_le he hb
  have bound : |a-A 0| ≤ (E 0 + W)/(1-q) := by
    apply le_of_tendsto (lim.sub_const (A 0)).abs
    refine Eventually.of_forall fun n => ?_
    change |A n - A 0| ≤ _
    rw [← Finset.sum_range_sub A n]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => jump i).trans (hb n))
  exact ⟨hs, by linarith [hs.tsum_le_of_sum_range_le hb]⟩

#print axioms excess_sum

-- claim: E3-t1-6@1
/-- Summation of larger-scale errors for the homogeneous excess.
Two decay factors a < b (corresponding to the faster exterior power
and the slower interior power) give a uniform bound with the slower
decay. The strict gap excludes a logarithmic loss. The one-step
comparison for the PDE must still be supplied. -/
theorem two_rates {E : ℕ → ℝ} {a b C : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 0 ≤ C) (step : ∀ n, E (n+1) ≤ b * E n + C * a^n) :
    ∀ n, E n ≤ b^n * (E 0 + C/(b-a)) := by
  have h := sub_pos.mpr hab
  let D := C/(b-a)
  have hd : 0 ≤ D := div_nonneg hc h.le
  have eq : D * (b-a) = C := div_mul_cancel₀ _ h.ne'
  have bound (n : ℕ) : E n + D * a^n ≤ b^n * (E 0 + D) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ']
      have eq' := congrArg (fun x : ℝ => x * a^n) eq
      have ih' := mul_le_mul_of_nonneg_left ih (ha.trans hab.le)
      linarith only [step n, eq', ih']
  exact fun n => (le_add_of_nonneg_right (mul_nonneg hd (pow_nonneg ha n))).trans (bound n)

#print axioms two_rates

end NonLocalLib.Application.E3Scales
