module

public import NonLocalLib.Kernel.SectorIntegral
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H7: from the L1 contour bounds to the combined finite-element rate

Jin, Lazarov and Zhou, UCL revised manuscript (2014), Theorems 3.1, 3.2
and 3.4, PDF pp. 14–16.
https://discovery.ucl.ac.uk/id/eprint/1459965/1/fracL1scheme_IMA_rev.pdf
SHA-256 3dee1420ca0d4778983bb6d1b489cfa0ffc0d1d6bc6fa3e98f2aeb52dc36fb5f.

For rough data take σ = 0, y = v and yh = Ph v. For regular data take
σ = α, y = Av and yh = Ah Rh v = Ph Av. The estimate uses the powers of
r from (3.9)–(3.10) and (3.12)–(3.13) on the respective contour pieces.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7
open NonLocalLib.Kernel.SectorIntegral Real
open scoped RealInnerProductSpace

variable {θ t τ σ α C J h : ℝ}

theorem sector (hl : π / 2 < θ) (hr : θ < π) (ht : 0 < t) (hs : 0 < τ) :
    Geometry (-cos θ) θ t τ (π / (τ * sin θ)) := by
  have hθ := pi_div_two_pos.trans hl
  have hp := sin_pos_of_pos_of_lt_pi hθ hr
  refine ⟨neg_pos.mpr (cos_neg_of_pi_div_two_lt_of_lt hl (by linarith)),
    hθ.le, ht, hs, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hs hp), one_mul, mul_comm π]
  exact mul_le_mul_of_nonneg_left ((sin_le_one θ).trans (by linarith [two_le_pi])) hs.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {z : SectorPart E} {u uh U y yh : E}

/-- Norm stability of the projected datum follows from its orthogonality
to the projection error. -/
theorem projected (ho : ⟪yh, y - yh⟫ = 0) : ‖yh‖ ≤ ‖y‖ := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero yh (y - yh) ho
  rw [add_sub_cancel] at he
  nlinarith [sq_nonneg ‖y - yh‖, norm_nonneg y, norm_nonneg yh]

/-- Integration of either temporal error kernel, including the rays
outside the truncation radius. -/
theorem time_error (hl : π / 2 < θ) (hr : θ < π) (ht : 0 < t) (hs : 0 < τ)
    (hσ : 0 ≤ σ) (hC : 0 ≤ C) (ho : ⟪yh, y - yh⟫ = 0)
    (hz : Controlled z (-cos θ) θ t τ (π / (τ * sin θ)) (1-σ) (C * ‖yh‖) 1)
    (he : uh - U = z.value θ) :
    ‖uh - U‖ ≤ factor (-cos θ) θ 1 * C * (τ * t ^ (σ-1)) * ‖y‖ := by
  have g := sector hl hr ht hs
  have hf := factor_nonneg g.damping g.angle 1
  have hq : factor (-cos θ) θ (1-σ) = factor (-cos θ) θ 1 := by
    simp [factor, max_eq_right (show 1 - σ ≤ 1 by linarith)]
  rw [he]
  have hb := hz.bound g
  rw [hq, pow_one, neg_sub] at hb
  apply hb.trans
  calc
    _ = factor (-cos θ) θ 1 * C * (τ * t ^ (σ-1)) * ‖yh‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (projected ho) (by positivity)

-- claim: H7-t3-4@1
/-- Both exponents in the combined estimate, with σ = 0 for L² data
(y = v) and σ = α for regular data (y = Av). Assumes the spatial estimate
of Theorem 2.1, orthogonality for the projected datum, the parametrized
temporal error identity and measurable kernel bounds on the rays and arc.
This integrates those bounds and recovers the full time and space scaling.
It does not prove the resolvent estimates, contour deformation, Ritz
commutation, or finite-element spatial approximation. -/
theorem combined_error (hl : π / 2 < θ) (hr : θ < π) (ht : 0 < t) (hs : 0 < τ)
    (ha : 0 < α) (ha' : α < 1) (hd : σ = 0 ∨ σ = α)
    (hC : 0 ≤ C) (ho : ⟪yh, y - yh⟫ = 0)
    (hz : Controlled z (-cos θ) θ t τ (π / (τ * sin θ)) (1-σ) (C * ‖yh‖) 1)
    (he : uh - U = z.value θ)
    (hx : ‖u - uh‖ ≤ J * (h^2 * t ^ (σ-α)) * ‖y‖) :
    ‖u - U‖ ≤ max J (factor (-cos θ) θ 1 * C) *
      (τ * t ^ (σ-1) + h^2 * t ^ (σ-α)) * ‖y‖ := by
  have hσ : 0 ≤ σ := by rcases hd with rfl | rfl <;> linarith
  have ht' := time_error hl hr ht hs hσ hC ho hz he
  let K := max J (factor (-cos θ) θ 1 * C)
  have hx' : ‖u - uh‖ ≤ K * (h^2 * t ^ (σ-α)) * ‖y‖ :=
    hx.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg _))
  have hy' : ‖uh - U‖ ≤ K * (τ * t ^ (σ-1)) * ‖y‖ :=
    ht'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _))
  have tri := norm_add_le (u - uh) (uh - U)
  rw [sub_add_sub_cancel] at tri
  refine tri.trans ((add_le_add hx' hy').trans_eq ?_)
  unfold K
  ring

#print axioms combined_error

end NonLocalLib.Application.H7
