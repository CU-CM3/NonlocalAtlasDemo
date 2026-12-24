module

public import NonLocalLib.Kernel.Energy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open MeasureTheory NonLocalLib.Kernel.Energy
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N15

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} {u v : E}

-- claim: N15-result-5@1
/-- Section 5.1, p. 19. Subtract the weak equations and test the energy
error against itself to obtain the exact load integral. The conforming trial
space and representation J of the energy elements by functions, with both
weak equations in the same normalization, remain inputs. -/
theorem loadIdentity {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (J : E →ₗ[ℝ] (X → ℝ)) (mem : v ∈ W)
    (continuous : ∀ z, ⟪u, z⟫ = ∫ x, f x * J z x ∂μ)
    (discrete : ∀ z ∈ W, ⟪v, z⟫ = ∫ x, f x * J z x ∂μ) :
    ‖u - v‖ ^ 2 = ∫ x, f x * (J u x - J v x) ∂μ := by
  have h := of_equations _ mem (fun z _ => continuous z) discrete
  rw [h.error_sq, continuous, map_sub]
  rfl

#print axioms loadIdentity

-- claim: N15-result-4@1
/-- Theorem 4.6, pp. 15–16. Combine best approximation with the explicit
choice ε = 1 / |log h|. The logarithmic power is one up to and including
s = 1/2, and one half above the threshold. Input C contains the data norm
and any s-dependent constants. The regularity and interpolation estimates
giving the ε-family of approximants are separate obligations. -/
theorem quasiUniform (g : Galerkin W u v) {h s C σ : ℝ} (hh : 0 < h)
    (small : h < 1) (range : |Real.log h|⁻¹ ≤ σ)
    (interpolate : ∀ ε : ℝ, 0 < ε → ε ≤ σ → ∃ z ∈ W,
      ‖u - z‖ ≤ C * (ε⁻¹) ^ (if 1 / 2 < s then 1 / 2 else 1 : ℝ) * h ^ (1 / 2 - ε)) :
    ‖u - v‖ ≤ C * Real.exp 1 * Real.sqrt h *
      (if 1 / 2 < s then Real.sqrt |Real.log h| else |Real.log h|) := by
  have neg := Real.log_neg hh small
  have pos : 0 < |Real.log h| := abs_pos.mpr neg.ne
  obtain ⟨z, hz, hbound⟩ := interpolate _ (inv_pos.mpr pos) range
  have factor : h ^ (1 / 2 - |Real.log h|⁻¹) = Real.sqrt h * Real.exp 1 := by
    rw [abs_of_neg neg, inv_neg, sub_neg_eq_add, Real.rpow_add hh,
      Real.rpow_inv_log hh small.ne, Real.sqrt_eq_rpow]
  rw [inv_inv, factor] at hbound
  refine (g.best hz).trans (hbound.trans (le_of_eq ?_))
  split
  · rw [Real.sqrt_eq_rpow |Real.log h|]
    ring
  · rw [Real.rpow_one]
    ring

#print axioms quasiUniform

-- claim: N15-result-1@1
/-- Theorem 4.9, p. 18. Derive the node-count rate on a graded mesh
using two-sided comparability a N^(-1/n) ≤ h ≤ b N^(-1/n), including the
constant from the lower bound inside the logarithm. Assumes the graded
interpolant estimate for s > 1/2. The graded construction, regularity
theory and comparability of h with the node count are outside this step. -/
theorem graded (g : Galerkin W u v) {h N a b C : ℝ} {n : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hN : 0 < N) (large : 1 ≤ Real.log N)
    (small : h ≤ 1) (hC : 0 ≤ C)
    (lower : a * N ^ (-(n : ℝ)⁻¹) ≤ h) (upper : h ≤ b * N ^ (-(n : ℝ)⁻¹))
    (interpolate : ∃ z ∈ W, ‖u - z‖ ≤ C * h * Real.sqrt |Real.log h|) :
    ‖u - v‖ ≤ (C * b * Real.sqrt ((n : ℝ)⁻¹ + |Real.log a|)) *
      N ^ (-(n : ℝ)⁻¹) * Real.sqrt (Real.log N) := by
  obtain ⟨z, hz, err⟩ := interpolate
  have hr : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hp := mul_pos ha (Real.rpow_pos_of_pos hN (-(n : ℝ)⁻¹))
  have hh := hp.trans_le lower
  have logs := Real.log_le_log hp lower
  rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN] at logs
  have log_bound : |Real.log h| ≤ ((n : ℝ)⁻¹ + |Real.log a|) * Real.log N := by
    rw [abs_of_nonpos (Real.log_nonpos hh.le small)]
    linarith only [logs, neg_le_abs (Real.log a),
      mul_le_mul_of_nonneg_left large (abs_nonneg (Real.log a))]
  have root := Real.sqrt_le_sqrt log_bound
  rw [Real.sqrt_mul (add_nonneg hr.le (abs_nonneg _))] at root
  refine (g.best hz).trans (err.trans ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left upper hC) root (Real.sqrt_nonneg _)
    (mul_nonneg hC (hh.le.trans upper))).trans (le_of_eq ?_)
  ring

#print axioms graded

end NonLocalLib.Application.N15
