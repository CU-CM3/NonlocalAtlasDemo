module

public import NonLocalLib.Application.H7ContinueSpectral
import Mathlib.Tactic.Positivity

/-!
# H7 · Time error with orthogonal or Ritz initialization

Jin, Lazarov and Zhou, UCL manuscript (2014), Section 2 and
Theorems 3.1–3.2, pp. 14–15. The underlying spaces are H = L²(Ω),
E = X_h with the induced L² inner product, and G the vector-valued
L² space. The function grad is evaluated only on finite element
functions and, in the Ritz case, the regular datum. Its values
outside the energy space are irrelevant. The proof does not
require quasi-uniformity or spatial regularity estimates.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real
open scoped RealInnerProductSpace

variable {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {α τ T : ℝ} {N n : ℕ} {A : E →ₗ[ℝ] E} {u du : ℝ → E} {v : ℕ → E}
  {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {x Ax : H}

/-- The defining variational identity for the discrete negative Laplacian. -/
def Galerkin (ι : E →ₗᵢ[ℝ] H) (grad : H → G) (A : E →ₗ[ℝ] E) : Prop :=
  ∀ w e, ⟪A w,e⟫ = ⟪grad (ι w),grad (ι e)⟫

theorem Galerkin.symmetric (h : Galerkin ι grad A) : A.IsSymmetric := by
  intro w e
  rw [h,real_inner_comm (A e) w,h,real_inner_comm]

theorem Galerkin.nonnegative (h : Galerkin ι grad A) (w : E) : 0 ≤ ⟪A w,w⟫ := by
  rw [h,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem projection_bound {w : E} (hp : ∀ e, ⟪w,e⟫ = ⟪x,ι e⟫) : ‖w‖ ≤ ‖x‖ := by
  rcases (norm_nonneg w).eq_or_lt with he|he
  · rw [← he]
    exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ he).mp
  rw [← sq,← real_inner_self_eq_norm_sq,hp]
  exact (le_abs_self _).trans (by simpa only [ι.norm_map] using abs_real_inner_le_norm x (ι w))

variable [FiniteDimensional ℝ E]

-- claim: H7-t3-1@1
/-- Theorem 3.1. Orthogonal data and homogeneous forcing. The constant
is 8/(1−α), independent of mesh, datum, step count and step size. -/
theorem rough (g : Galerkin ι grad A) (h : Evolution α τ T N A u du v)
    (hp : ∀ e, ⟪u 0,e⟫ = ⟪x,ι e⟫) (hn : 0 < n) (hn' : n ≤ N) :
    ‖u (τ*n)-v n‖ ≤ K α * (τ * (τ*n)^(-1:ℝ)) * ‖x‖ := by
  have hk := K_pos h.order h.subunit
  have hτ := h.step
  exact (h.spectral g.symmetric g.nonnegative hn hn').1.trans
    (mul_le_mul_of_nonneg_left (projection_bound hp) (by positivity))

-- claim: H7-t3-2@1
/-- Theorem 3.2. The weak action of the continuous negative Laplacian
on x and the defining Ritz equations give the projection identity
for A_h R_h x. No estimate on the Ritz map is assumed. -/
theorem regular (g : Galerkin ι grad A) (h : Evolution α τ T N A u du v)
    (hAx : ∀ e, ⟪Ax,ι e⟫ = ⟪grad x,grad (ι e)⟫)
    (hr : ∀ e, ⟪grad (ι (u 0)),grad (ι e)⟫ = ⟪grad x,grad (ι e)⟫)
    (hn : 0 < n) (hn' : n ≤ N) :
    ‖u (τ*n)-v n‖ ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * ‖Ax‖ := by
  have hp (e : E) : ⟪A (u 0),e⟫ = ⟪Ax,ι e⟫ := by rw [g,hr,hAx]
  have hk := K_pos h.order h.subunit
  have hg := Gamma_pos_of_pos (sub_pos.mpr h.subunit)
  have hτ := h.step
  exact (h.spectral g.symmetric g.nonnegative hn hn').2.trans
    (mul_le_mul_of_nonneg_left (projection_bound hp) (by positivity))

#print axioms rough
#print axioms regular

end NonLocalLib.Application.H7Continue
