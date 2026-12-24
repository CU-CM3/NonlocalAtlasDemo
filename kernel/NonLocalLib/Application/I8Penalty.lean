module

public import NonLocalLib.Application.I8
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I8 · Penalty consistency and regularization

Antil, Khatri and Warma, Inverse Problems 35 (2019).
Keep the Robin approximation parameter n separate from the control
regularization coefficient ξ.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I8Penalty

open scoped RealInnerProductSpace

variable {V H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem cancel {x y : ℝ} (hx : 0 ≤ x) (h : x^2 ≤ x*y) (hy : 0 ≤ y) : x ≤ y := by
  rcases hx.eq_or_lt with hx | hx
  · rwa [← hx]
  · exact le_of_mul_le_mul_left (by simpa only [sq] using h) hx

-- claim: I8-result-1@1
/-- Robin-to-Dirichlet approximation in Theorem 6.3(a), (6.17)–(6.23).
Use the tested exterior penalty bound, the residual flux identity and a
stable dual test with zero exterior trace to obtain the 1/n rate inside
and outside. E acts on trial and test states, R and S restrict them to
the interior and exterior. The dual regularity, the exterior coercivity
bound and identification of the fluxes are inputs. -/
theorem robinRate (E : V → V → ℝ) (R : V → H) (S : V → Z)
    (w : H → V) (N : V → Z) (g : Z) (e : V) {n a C : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hc : 0 ≤ C)
    (hp : a*n*‖S e‖^2 ≤ E e e)
    (he : ∀ v, E e v = ⟪S v, g⟫)
    (hz : ∀ η, S (w η) = 0)
    (hd : ∀ η, ⟪R e, η⟫ = E e (w η) - ⟪S e, N (w η)⟫)
    (hb : ∀ η, ‖N (w η)‖ ≤ C * ‖η‖) :
    ‖S e‖ ≤ ‖g‖ / (a*n) ∧ ‖R e‖ ≤ C * (‖g‖ / (a*n)) := by
  have hext : ‖S e‖ ≤ ‖g‖ / (a*n) := by
    apply cancel (norm_nonneg _) _ (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (mul_pos ha hn), mul_comm]
    exact hp.trans ((he e).trans_le (real_inner_le_norm _ _))
  refine ⟨hext, ?_⟩
  have h : ‖R e‖^2 ≤ ‖S e‖ * (C * ‖R e‖) := by
    have h₁ := hd (R e)
    rw [real_inner_self_eq_norm_sq, he, hz, inner_zero_left, zero_sub] at h₁
    rw [h₁]
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
  refine (cancel (norm_nonneg _) ?_ (mul_nonneg hc (norm_nonneg (S e)))).trans
    (mul_le_mul_of_nonneg_left hext hc)
  linarith only [h]
#print axioms robinRate

-- claim: I8-result-6@1
/-- Section 7.1 and (7.1). A discrete counterpart of the penalty
argument, under a fixed-space exterior stability estimate. Explicitly
retain the n-independent spatial and truncation error J separating the
discrete Dirichlet reference from the benchmark. This does not certify
the observed slope on the 2,920 degree-of-freedom mesh. -/
theorem fixedSpace [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (R : V →ₗ[ℝ] H) (S : V →ₗ[ℝ] Z)
    (w : H → V) (N : V → Z) (g : Z) (d u : V) (exactState : H) {n C J : ℝ}
    (hn : 0 < n) (hc : 0 ≤ C)
    (hp : ∀ v, 0 ≤ B v v)
    (he : ∀ v, B d v = ⟪S v, g⟫)
    (hu : ∀ v, B u v = n * ⟪S v, S d - S u⟫)
    (hz : ∀ η, S (w η) = 0)
    (hd : ∀ η, ⟪R (d-u), η⟫ = B (d-u) (w η) - ⟪S (d-u), N (w η)⟫)
    (hb : ∀ η, ‖N (w η)‖ ≤ C * ‖η‖)
    (href : ‖R d - exactState‖ ≤ J) :
    ‖R u - exactState‖ ≤ J + C * (‖g‖ / n) := by
  let E (x y : V) := B x y + n * ⟪S y, S x⟫
  have hp' : 1*n*‖S (d-u)‖^2 ≤ E (d-u) (d-u) := by
    unfold E
    rw [real_inner_self_eq_norm_sq, one_mul]
    exact le_add_of_nonneg_left (hp _)
  have he' (v : V) : E (d-u) v = ⟪S v, g⟫ := by
    unfold E
    rw [map_sub, LinearMap.sub_apply, he, hu, map_sub, sub_add_cancel]
  have hd' (η : H) : ⟪R (d-u), η⟫ = E (d-u) (w η) - ⟪S (d-u), N (w η)⟫ := by
    unfold E
    rw [hd, hz, inner_zero_left, mul_zero, add_zero]
  have h := (robinRate E R S w N g (d-u) hn zero_lt_one hc hp' he' hz hd' hb).2
  rw [one_mul, map_sub, norm_sub_rev] at h
  calc
    _ ≤ ‖R u - R d‖ + ‖R d - exactState‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := (add_le_add h href).trans_eq (add_comm _ _)
#print axioms fixedSpace

-- claim: I8-result-7@1
/-- Section 7.2. If the observation data, forward model and admissible
set stay fixed and each fit is a global minimizer, increasing ξ reduces
the control norm. Also bound the change in data misfit from both sides.
This explains one trend and does not establish a numerical plateau
or reproduce Figures 3 and 4. -/
theorem regularization {Y : Type*} [NormedAddCommGroup Y]
    (misfit : Y → ℝ) (A : Set Y) {z w : Y}
    (hz : z ∈ A) (hw : w ∈ A) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h₁ : ∀ x ∈ A, misfit z + a/2 * ‖z‖^2 ≤ misfit x + a/2 * ‖x‖^2)
    (h₂ : ∀ x ∈ A, misfit w + b/2 * ‖w‖^2 ≤ misfit x + b/2 * ‖x‖^2) :
    ‖w‖ ≤ ‖z‖ ∧ misfit z ≤ misfit w ∧
      misfit w - misfit z ≤ b/2 * (‖z‖^2 - ‖w‖^2) := by
  have hs : ‖w‖^2 ≤ ‖z‖^2 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
    linarith only [h₁ w hw, h₂ z hz]
  refine ⟨le_of_sq_le_sq hs (norm_nonneg _), ?_, ?_⟩
  · linarith only [h₁ w hw, mul_le_mul_of_nonneg_left hs ha]
  · linarith only [h₂ z hz]
#print axioms regularization

end NonLocalLib.Application.I8Penalty
