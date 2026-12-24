module

public import NonLocalLib.Kernel.Balance
public import NonLocalLib.Kernel.Campanato
public import NonLocalLib.Kernel.PowerTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Mean oscillations and the first Hölder exponent

Brasco, Lindgren and Schikorra, Theorems 3.1 and 3.6 (PDF pp. 15–16,
19–20). The real number N is the dimension parameter, and γ is the
positive source exponent from (3.5). Neighborhoods are normalized.
-/

public section
namespace NonLocalLib.Application.E4
open MeasureTheory Real Filter Topology NonLocalLib.Kernel Oscillation Campanato
variable {X : Type*} [MeasurableSpace X] {u : X → ℝ}
    {a b C p N α γ R T M A B r : ℝ}

-- claim: E4-t3-1@1
/-- Deduce the normalized (3.2) from the (3.1) range bound on a ball.
M is the larger-ball mean of |v|^p and T is the exterior tail. The
oscillation estimate itself is a separate analytic input. -/
theorem meanDecay {μ : Measure X} [IsProbabilityMeasure μ]
    (hp : 1 < p) (hC : 0 ≤ C) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hu : Integrable u μ) (ha : ∀ᵐ x ∂μ, a ≤ u x) (hb : ∀ᵐ x ∂μ, u x ≤ b)
    (hi : Integrable (fun x => |u x - ∫ y, u y ∂μ| ^ p) μ)
    (hosc : b-a ≤ C * (r/R)^α * (M^p⁻¹ + T)) :
    moment u p μ ≤ (2^p*C^p) * (r/R)^(α*p) * (M + T^p) := by
  have hp' := zero_lt_one.trans hp
  have lo : a ≤ ∫ x, u x ∂μ := by simpa using integral_mono_ae (integrable_const a) hu ha
  have up : (∫ x, u x ∂μ) ≤ b := by simpa using integral_mono_ae hu (integrable_const b) hb
  apply (envelope hp'.le hu ha hb hi).trans
  apply (rpow_le_rpow (sub_nonneg.mpr (lo.trans up)) hosc hp'.le).trans
  rw [mul_rpow (by positivity) (by positivity),mul_rpow hC (by positivity),
    ← rpow_mul (div_nonneg hr hR)]
  have h := PowerTest.sum_power hp'.le (rpow_nonneg hM p⁻¹) hT
  rw [rpow_inv_rpow hM hp'.ne'] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  ring

#print axioms meanDecay

-- claim: E4-t3-6@1
/-- From the two-scale comparison on p-th moments, choose the larger
radius, balance the powers, construct the dyadic mean limit and prove
the local Hölder estimate with exponent αγ/(N+αp+γ). A and B include
the forcing, boundedness and tail terms of p. 20. Doubling, the PDE
comparison and identification at almost every differentiation point
remain external to this implication. -/
theorem firstExponent {Z : Type*} [MetricSpace Z] {μ : Z → ℝ → Measure X}
    (hp : 2 ≤ p) (hN : 0 < N) (ha : 0 < α) (hg : 0 < γ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R) (h1 : R ≤ 1)
    (b : Neighborhoods μ u p C R)
    (h : ∀ x t, 0 < t → t ≤ R → ∀ s, t ≤ s → s ≤ R^Balance.θ N α p γ →
      moment u p (μ x t) ≤ A * ((s/t)^N * s^γ) + B * (t/s)^(α*p)) :
    ∃ v : Z → ℝ, (∀ x, Tendsto (fun n => ∫ t, u t ∂μ x (radius R n)) atTop (𝓝 (v x))) ∧
      ∀ x y, dist x y ≤ R/2 → dist (v x) (v y) ≤
        factor ((C*(A+B))^p⁻¹) (Balance.β N α p γ) * dist x y ^ Balance.β N α p γ := by
  have hp' := le_trans (by norm_num : (1:ℝ) ≤ 2) hp
  have h0 := zero_lt_one.trans_le hp'
  apply representative hR (by unfold Balance.β; positivity) hC (add_nonneg hA hB) hp' b
  exact fun x t ht ht' => Balance.decay hN ha h0 hg ht ht' h1 (h x t ht ht')

#print axioms firstExponent

end NonLocalLib.Application.E4
