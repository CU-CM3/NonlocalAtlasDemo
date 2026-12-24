module

public import NonLocalLib.Application.L12
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# L12 · The bias and variance balance in Theorem 3.3

Lu, Maggioni, Tang and Zhong (2019), equation [7]. The real-valued
balancing parameter is kept separate from the chosen model dimension.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.L12Rate

open MeasureTheory Real

theorem variance {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (h₂ : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have hp : 0 ≤ ∫ x, f x^2 - (2*c)*f x + c^2 ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ f x^2 - (2*c)*f x + c^2
    linarith only [sq_nonneg (f x - c)]
  have hs : Integrable (fun x => f x^2 - (2*c)*f x) μ := h₂.sub (hf.const_mul (2*c))
  rw [integral_add hs (integrable_const (c^2)),
    integral_sub h₂ (hf.const_mul _), integral_const_mul, integral_const] at hp
  simp only [probReal_univ, one_smul] at hp
  unfold c at hp
  linarith only [hp]

-- claim: L12-t3-3@2
/-- Theorem 3.3. Given an expected squared-error oracle inequality
for the weighted interaction-law error f, recover the first-moment
rate with explicit dependence on coercivity. A real or rounded
dimension n between n* and 2n* is allowed. The empirical process
estimate, approximation and coercivity itself remain inputs. -/
theorem balance {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (h₂ : Integrable (fun x => f x ^ 2) μ)
    {M n s c V B : ℝ} (hM : 1 < M) (hs : 0 < s) (hc : 0 < c)
    (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hn : (M / Real.log M)^(1/(2*s+1)) ≤ n)
    (hn' : n ≤ 2 * (M / Real.log M)^(1/(2*s+1)))
    (ho : c^2 * (∫ x, f x^2 ∂μ) ≤ V * n * (Real.log M / M) + B * (n^(-s))^2) :
    (∫ x, f x ∂μ) ≤ √(2*V+B) / c * (Real.log M / M)^(s/(2*s+1)) := by
  have hm : 0 < M := zero_lt_one.trans hM
  have hlog := Real.log_pos hM
  let r := Real.log M / M
  let a := (M / Real.log M)^(1/(2*s+1))
  let b := r^(s/(2*s+1))
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have inv : M / Real.log M = r⁻¹ := by unfold r; rw [inv_div]
  have ea : a = r ^ (-(1/(2*s+1))) := by
    unfold a
    rw [inv, Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  have e₁ : a * r = b^2 := by
    rw [ea]
    unfold b
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add_one hr.ne']
    congr 1
    push_cast
    field_simp
    ring
  have e₂ : a ^ (-s) = b := by
    rw [ea, ← Real.rpow_mul hr.le]
    unfold b
    congr 1
    ring
  have hrate : V * n * r ≤ 2*V*b^2 := by
    rw [← e₁]
    linarith only [mul_le_mul_of_nonneg_right hn' (mul_nonneg hV hr.le)]
  have hbias : B * (n^(-s))^2 ≤ B*b^2 := by
    have hand : 0 < n := ha.trans_le hn
    apply mul_le_mul_of_nonneg_left _ hB
    apply pow_le_pow_left₀ (by positivity)
    rw [← e₂]
    exact Real.rpow_le_rpow_of_nonpos ha hn (neg_nonpos.mpr hs.le)
  change (∫ x, f x ∂μ) ≤ √(2*V+B) / c * b
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  change c^2 * (∫ x, f x^2 ∂μ) ≤ V * n * r + B * (n^(-s))^2 at ho
  linarith only [mul_le_mul_of_nonneg_left (variance hf h₂) (sq_nonneg c), ho, hrate, hbias]
#print axioms balance

end NonLocalLib.Application.L12Rate
