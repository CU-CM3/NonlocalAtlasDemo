module

public import NonLocalLib.Kernel.Optimality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# I7 · Optimal control of the integral fractional Laplacian, arXiv:1810.04262v1
-/

public section

namespace NonLocalLib.Application.I7

open NonLocalLib.Kernel.Optimality MeasureTheory Filter
open scoped RealInnerProductSpace

-- claim: I7-result-2@1
/-- Equations (14)–(18), p. 6. Prove that the global variational inequality,
Hilbert projection and almost-everywhere clipping rule agree. The adjoint
equation, representation of the pairing by an integral, admissibility of the
clipped function and product integrability are inputs. R selects representatives. -/
theorem pointwiseRule {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H → X → ℝ) (z p : H) {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b)
    {K : Set H} (cv : Convex ℝ K) (hz : z ∈ K)
    (bounds : ∀ v ∈ K, ∀ᵐ x ∂μ, R v x ∈ Set.Icc a b)
    (clip : ∃ q ∈ K, ∀ᵐ x ∂μ, R q x = min b (max a (-R p x / α)))
    (finite : ∀ v ∈ K, Integrable (fun x => (R p x + α * R z x) * (R v x - R z x)) μ)
    (pair : ∀ v ∈ K, ⟪p + α • z, v - z⟫ =
      ∫ x, (R p x + α * R z x) * (R v x - R z x) ∂μ) :
    ((∀ v ∈ K, 0 ≤ ⟪p + α • z, v - z⟫) ↔
      ∀ᵐ x ∂μ, R z x = min b (max a (-R p x / α))) ∧
    (‖(-α⁻¹) • p - z‖ = ⨅ v : K, ‖(-α⁻¹) • p - (v : H)‖ ↔
      ∀ᵐ x ∂μ, R z x = min b (max a (-R p x / α))) := by
  let c := fun x => min b (max a (-R p x / α))
  have scalar (x : X) (w : ℝ) (hw : w ∈ Set.Icc a b) :
      0 ≤ (R p x + α * c x) * (w - c x) := by
    unfold c
    by_cases lo : -R p x / α ≤ a
    · rw [max_eq_left lo, min_eq_right hab]
      exact mul_nonneg (by linarith only [(div_le_iff₀ hα).mp lo]) (sub_nonneg.mpr hw.1)
    rw [max_eq_right (le_of_not_ge lo)]
    by_cases hi : b ≤ -R p x / α
    · rw [min_eq_left hi]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [(le_div_iff₀ hα).mp hi])
        (sub_nonpos.mpr hw.2)
    rw [min_eq_right (le_of_not_ge hi), mul_div_cancel₀ _ hα.ne', add_neg_cancel, zero_mul]
  rw [← projection_iff cv hz hα, and_self]
  constructor
  · intro vi
    obtain ⟨q, hq, hclip⟩ := clip
    let g := fun x => (R p x + α * R z x) * (R q x - R z x)
    have lower : ∀ᵐ x ∂μ, α * (R z x - c x) ^ 2 ≤ -g x := by
      filter_upwards [hclip, bounds z hz] with x qx zx
      unfold g
      change R q x = c x at qx
      rw [qx]
      linarith only [scalar x _ zx]
    have nonneg : 0 ≤ᵐ[μ] -g := lower.mono fun x hx =>
      (mul_nonneg hα.le (sq_nonneg _)).trans hx
    have integral : (∫ x, (-g) x ∂μ) = 0 := by
      apply le_antisymm _ (integral_nonneg_of_ae nonneg)
      have pos := vi q hq
      rw [pair q hq] at pos
      rw [show (∫ x, (-g) x ∂μ) = -(∫ x, g x ∂μ) from integral_neg g]
      exact neg_nonpos.mpr pos
    have zero := (integral_eq_zero_iff_of_nonneg_ae nonneg (finite q hq).neg).mp integral
    filter_upwards [lower, zero] with x hx ex
    change -g x = 0 at ex
    rw [ex] at hx
    have eq := le_antisymm hx (mul_nonneg hα.le (sq_nonneg _))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left hα.ne'))
  · intro formula v hv
    rw [pair v hv]
    apply integral_nonneg_of_ae
    filter_upwards [formula, bounds v hv] with x hx hxv
    rw [hx]
    exact scalar x _ hxv

#print axioms pointwiseRule

end NonLocalLib.Application.I7
