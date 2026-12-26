module

public import NonLocalLib.Application.H10ContinueGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H10 · The Mittag–Leffler series and its discrete convolution

Equation (1.2) and Lemma 2.3 of Liao, McLean and Zhang,
arXiv:1803.09879v3, pp. 1 and 9. A direct comparison with a geometric
series proves summability before any exchange of sums. The final
bound has no division by the growth constant, so it also applies
when all coefficients vanish.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H10Continue
open MeasureTheory Real Finset NonLocalLib.Kernel.ComplementaryWeights

variable {α z x y r t πA ρ Λ : ℝ}

/-- A unit interval in the defining integral gives a uniform lower
bound on the Gamma denominator for every nonnegative exponent. -/
theorem gamma_lower (hr : 0 < r) (hx : 0 ≤ x) :
    exp (-(r+1)) * r ^ x ≤ Gamma (x+1) := by
  have hp : 0 < x+1 := by linarith
  have hi := GammaIntegral_convergent hp
  rw [Gamma_eq_integral hp, add_sub_cancel_right]
  simp only [add_sub_cancel_right] at hi
  have hsub : Set.Ioc r (r+1) ⊆ Set.Ioi (0:ℝ) := fun _ hy => hr.trans hy.1
  calc
    _ = ∫ _s in Set.Ioc r (r+1), exp (-(r+1)) * r ^ x := by
      rw [setIntegral_const, volume_real_Ioc, add_sub_cancel_left, max_eq_left zero_le_one,
        one_smul]
    _ ≤ ∫ s in Set.Ioc r (r+1), exp (-s) * s ^ x :=
      setIntegral_mono_on intervalIntegrable_const.1 (hi.mono_set hsub) measurableSet_Ioc
        (fun s hs => mul_le_mul (exp_le_exp.mpr (neg_le_neg hs.2))
          (rpow_le_rpow hr.le hs.1.le hx) (rpow_nonneg hr.le _) (exp_pos _).le)
    _ ≤ _ := setIntegral_mono_set hi
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
        exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt hs) x))
      (Filter.Eventually.of_forall fun _ h => hsub h)

/-- Term k of Eα(z). -/
def term (α z : ℝ) (k : ℕ) := z ^ k / Gamma (α * k + 1)

/-- Mittag–Leffler function as in (1.2). Here the argument is nonnegative. -/
def mittagLeffler (α z : ℝ) := ∑' k, term α z k

theorem term_nonneg (ha : 0 < α) (hz : 0 ≤ z) (k : ℕ) : 0 ≤ term α z k :=
  div_nonneg (pow_nonneg hz _) (Gamma_pos_of_pos (by positivity)).le

theorem term_zero (α z : ℝ) : term α z 0 = 1 := by simp [term]

theorem summable_term (ha : 0 < α) (hz : 0 ≤ z) : Summable (term α z) := by
  let R := (z+1) ^ α⁻¹
  have hp : 0 < z + 1 := by linarith
  have hr : 0 < R := rpow_pos_of_pos hp _
  have he : R ^ α = z + 1 := rpow_inv_rpow hp.le ha.ne'
  have hg := summable_geometric_of_lt_one (div_nonneg hz hp.le)
    ((div_lt_one hp).mpr (by linarith))
  refine Summable.of_nonneg_of_le (term_nonneg ha hz) ?_ (hg.mul_left (exp (-(R+1)))⁻¹)
  intro m
  have h := gamma_lower hr (show 0 ≤ α * (m:ℝ) by positivity)
  rw [rpow_mul_natCast hr.le, he] at h
  calc
    _ ≤ z ^ m / (exp (-(R+1)) * (z+1)^m) :=
      div_le_div_of_nonneg_left (pow_nonneg hz _) (by positivity) h
    _ = _ := by rw [div_pow]; ring

theorem mittagLeffler_ge_one (ha : 0 < α) (hz : 0 ≤ z) :
    1 ≤ mittagLeffler α z := by
  rw [← term_zero α z]
  exact (summable_term ha hz).le_tsum 0 fun i _ => term_nonneg ha hz i

theorem mittagLeffler_mono (ha : 0 < α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    mittagLeffler α x ≤ mittagLeffler α y := by
  apply (summable_term ha hx).tsum_le_tsum _ (summable_term ha (hx.trans hxy))
  intro k
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy k)
    (Gamma_pos_of_pos (by positivity)).le

theorem scaled_term (ht : 0 ≤ t) (μ α : ℝ) (k : ℕ) :
    term α (μ * t^α) k = μ^k * power (α*k) t := by
  rw [term, power, mul_pow, rpow_mul_natCast ht, mul_div_assoc]

variable {A : ℕ → ℕ → ℝ} {s p : ℕ → ℝ} {n N : ℕ}

/-- Lemma 2.3 at the growth parameter used in (3.2), with the
constant moved to the left. The sum excludes the final time row. -/
theorem Grid.convolve (h : Grid α πA ρ s A N) (hn : n < N)
    (hp : Row A (n+1) p) (hΛ : 0 ≤ Λ) :
    let μ := 2 * max 1 ρ * πA * Λ
    2 * Λ * (∑ j ∈ range n, p j * mittagLeffler α (μ * (s (j+1))^α)) ≤
      mittagLeffler α (μ * (s (n+1))^α) - 1 := by
  intro μ
  have hm : 0 ≤ μ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (zero_le_one.trans (le_max_left _ _))) h.factor.le) hΛ
  let z := fun j => μ * (s (j+1)) ^ α
  have hz (j : ℕ) (hj : j ≤ n) : 0 ≤ z j :=
    mul_nonneg hm (rpow_nonneg (h.node_nonneg (by omega)) _)
  let I := fun j m => p j * term α (z j) m
  have key (m : ℕ) :
      2 * Λ * (∑ j ∈ range n, I j m) ≤ term α (z n) (m+1) := by
    have hβ := mul_pos h.order (show 0 < ((m+1:ℕ):ℝ) by positivity)
    have hx := h.power_estimate hn hp hβ
    rw [show α * ((m+1:ℕ):ℝ) - α = α * m by push_cast; ring] at hx
    have hs : (∑ j ∈ range n, I j m) =
        μ ^ m * ∑ j ∈ range n, p j * power (α*m) (s (j+1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      unfold I z
      rw [scaled_term (h.node_nonneg (by omega : j+1 ≤ N))]
      ring
    rw [hs, show z n = μ * (s (n+1))^α from rfl, scaled_term (h.node_nonneg hn), pow_succ]
    calc
      _ = (2*Λ*μ^m) * ∑ j ∈ range n, p j * power (α*m) (s (j+1)) := by ring
      _ ≤ (2*Λ*μ^m) * (max 1 ρ * πA * power (α*(↑(m+1:ℕ):ℝ)) (s (n+1))) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by unfold μ; ring
  have he (j : ℕ) (hj : j ∈ range n) : Summable (I j) :=
    (summable_term h.order (hz j (mem_range.mp hj).le)).mul_left _
  have hl := (summable_sum he).mul_left (2*Λ)
  have hr := summable_term h.order (hz n le_rfl)
  have hk := hl.tsum_le_tsum key ((summable_nat_add_iff 1).mpr hr)
  rw [tsum_mul_left, Summable.tsum_finsetSum he] at hk
  have heq : (∑' m, term α (z n) (m+1)) = mittagLeffler α (z n) - 1 := by
    rw [mittagLeffler, hr.tsum_eq_zero_add, term_zero]
    ring
  rw [heq] at hk
  simp only [I, tsum_mul_left] at hk
  exact hk

#print axioms Grid.convolve

end NonLocalLib.Application.H10Continue
