module

public import NonLocalLib.Application.L1
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# L1 · Feasible descent in the Bernstein correction

You et al., arXiv:2005.10076v1, (3.12)–(3.14). The Hilbert
space H stacks the training outputs with the sampling weights.
A common normalization of the squared loss does not affect strict
descent. U and V hold the correction profile in L¹ and its integrated
rows in L∞ respectively.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.L1Fit

open NonLocalLib.Application.L1
open scoped RealInnerProductSpace

variable {U V H : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def budget (P : (ℕ → ℝ) →ₗ[ℝ] U) (Q : (ℕ → ℝ) →ₗ[ℝ] V) (D : ℕ → ℝ) :=
  ‖P D‖ / 2 + ‖Q D‖ / 2

theorem scale (P : (ℕ → ℝ) →ₗ[ℝ] U) (Q : (ℕ → ℝ) →ₗ[ℝ] V)
    {t : ℝ} (ht : 0 ≤ t) (D : ℕ → ℝ) :
    budget P Q (t • D) = t * budget P Q D := by
  unfold budget
  rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  ring

theorem expansion (n : ℕ) (C D : ℕ → ℝ) (t r : ℝ) :
    profile n (C + t • D) r = profile n C r + t * profile n D r := by
  unfold profile NonLocalLib.Kernel.Quadrature.eval
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- claim: L1-result-2@2
/-- Constrained least squares (3.12)–(3.14). Given linear sampling F
and the two linear maps in N, any negative residual correlation allows
a strictly feasible signed correction with smaller loss. The base
profile stays nonnegative. To apply this, choose maps which depend only on
coefficients through degree n. Their construction from the continuum integrals
and finding such a direction are separate. -/
theorem descent (n : ℕ) (P : (ℕ → ℝ) →ₗ[ℝ] U) (Q : (ℕ → ℝ) →ₗ[ℝ] V)
    (F : (ℕ → ℝ) →ₗ[ℝ] H) (f : H) (C D : ℕ → ℝ)
    {κ : ℝ} (hk : 0 < κ) (hc : ∀ i ≤ n, 0 ≤ C i)
    (h : ⟪F C - f, F D⟫ < 0) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ profile n C r) ∧
      ∃ t : ℝ, 0 < t ∧ budget P Q (t • D) < 1 / (2*κ) ∧
        ‖F (C + t • D) - f‖^2 < ‖F C - f‖^2 ∧
        ∀ r, profile n (C + t • D) r = profile n C r + t * profile n D r := by
  have hN : 0 ≤ budget P Q D := by unfold budget; positivity
  have hp : 0 < -⟪F C - f, F D⟫ := neg_pos.mpr h
  obtain ⟨t, ht, ht'⟩ := exists_between
    (show 0 < min ((1/(2*κ))/(budget P Q D + 1))
      (-⟪F C - f, F D⟫ / (‖F D‖^2 + 1)) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  refine ⟨fun r hr => profile_nonneg hr n hc, t, ht, ?_, ?_, expansion n C D t⟩
  · rw [scale P Q ht.le]
    linarith only [ht, (lt_div_iff₀ (by positivity : 0 < budget P Q D + 1)).mp h₁]
  · have he : t*‖F D‖^2 + 2*⟪F C - f, F D⟫ < 0 := by
      linarith only [ht, h, (lt_div_iff₀ (by positivity : 0 < ‖F D‖^2 + 1)).mp h₂]
    rw [map_add, map_smul, add_sub_right_comm, norm_add_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    linarith only [mul_neg_of_pos_of_neg ht he]
#print axioms descent

end NonLocalLib.Application.L1Fit
