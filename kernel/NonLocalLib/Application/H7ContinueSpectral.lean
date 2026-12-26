module

public import NonLocalLib.Application.H7ContinueSystem
import Mathlib.Tactic.Positivity

/-!
# H7 · Spectral lift with no dimension factor

Diagonalize the real symmetric operator by the finite-dimensional
spectral theorem. Parseval transfers both uniform scalar estimates.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α τ T C : ℝ} {N n : ℕ} {A : E →ₗ[ℝ] E} {u du : ℝ → E} {v : ℕ → E}

theorem parseval_bound {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ E)
    {x y : E} (hC : 0 ≤ C) (h : ∀ i, |⟪B i,x⟫| ≤ C * |⟪B i,y⟫|) :
    ‖x‖ ≤ C * ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [← B.sum_sq_inner_right x,mul_pow,← B.sum_sq_inner_right y,mul_sum]
  apply sum_le_sum
  intro i _
  have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))).mpr (h i)
  simpa only [mul_pow,sq_abs] using hh

theorem Evolution.spectral [FiniteDimensional ℝ E]
    (h : Evolution α τ T N A u du v) (hA : A.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪A x,x⟫) (hn : 0 < n) (hn' : n ≤ N) :
    ‖u (τ*n)-v n‖ ≤ K α * (τ * (τ*n)^(-1:ℝ)) * ‖u 0‖ ∧
    ‖u (τ*n)-v n‖ ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * ‖A (u 0)‖ := by
  let B := hA.eigenvectorBasis rfl
  let μ := hA.eigenvalues rfl
  have he (i : Fin (Module.finrank ℝ E)) : A (B i) = μ i • B i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.apply_eigenvectorBasis rfl i
  have hμ (i : Fin (Module.finrank ℝ E)) : 0 ≤ μ i := by
    have hi := hp (B i)
    rwa [he,real_inner_smul_left,real_inner_self_eq_norm_sq,B.norm_eq_one,one_pow,mul_one] at hi
  have hs (i : Fin (Module.finrank ℝ E)) := h.project hA _ (he i) (hμ i) hn hn'
  have hk := K_pos h.order h.subunit
  have hg := Gamma_pos_of_pos (sub_pos.mpr h.subunit)
  have hτ := h.step
  exact ⟨parseval_bound B (by positivity) (fun i => (hs i).1),
    parseval_bound B (by positivity) (fun i => (hs i).2)⟩

#print axioms Evolution.spectral

end NonLocalLib.Application.H7Continue
