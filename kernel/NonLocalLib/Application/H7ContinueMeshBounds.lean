module

public import NonLocalLib.Application.H7ContinueMeshComparison
public import NonLocalLib.Application.H7ContinueMeshSteps
public import NonLocalLib.Application.H7ContinueMeshEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Spatial and space-time errors on polygonal P1 meshes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {R : Polytope d}
  {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E}

  {j : G →L[ℝ] H} {F : BoundedContinuousFunction (↥R.body) ℝ →L[ℝ] H}

open NonLocalLib.Kernel.CaputoCell

variable {α τ T μ : ℝ} {n : ℕ} {u du : ℝ → H} {uh dh : ℝ → E} {v : ℕ → E}
  {x e Ax : H} {X Y : ℕ → H} {Z : EnergySpace R j}

variable [CompleteSpace H] [CompleteSpace G] [FiniteDimensional ℝ E]

-- claim: H7-t2-1@1
/-- The two estimates of Theorem 2.1, Jin–Lazarov–Zhou p. 5.
The times of the exact and Galerkin solutions are equal. In part
(b), this means t = tₙ when reading the displayed grid-time notation.
The only mesh factor in the constants is the shape coefficient κ. -/
theorem mesh_spatial (L : Trial Z ι A κ h) (hd₀ : 0 < d) (hd : d ≤ 3)
    (r : WeakPDE α T j u) (s : Semidiscrete α T A uh dh)
    (ha : 0 < α) (ha' : α < 1) (ht : t ∈ Ioc 0 T) :
    (∀ Ax, L.Smooth (u 0) Ax (uh 0) →
      ‖u t-ι (uh t)‖ ≤
        (2 * K α * Gamma (1-α) + 43 * (shapeCost d κ)^2) * h^2 * ‖Ax‖) ∧
    ((∀ w, ⟪uh 0,w⟫ = ⟪u 0,ι w⟫) →
      ‖u t-ι (uh t)‖ ≤
        (2 * K α + spaceK α (shapeCost d κ)) * (h^2 * t^(-α)) * ‖u 0‖) := by
  obtain ⟨n,τ,hn,hτ,het,hreg,hrough⟩ := fine_grid α ht.1 L.size
  obtain ⟨V,h₀,hstep⟩ := L.galerkin.grid ha ha' hτ (uh 0)
  have hlast := het.le.trans ht.2
  have ev : Evolution α τ T n A uh dh V := ⟨ha,ha',hτ,hlast,s.cont,s.deriv,s.finite,
    s.eq,h₀,fun k _ => hstep k⟩
  have he := L.grid hd₀ hd r ha ha' (ev.scheme le_rfl) hτ hn hlast
  rw [het,h₀] at he
  have ht₁ := norm_add_le (u t-ι (V n)) (ι (V n)-ι (uh t))
  rw [sub_add_sub_cancel,← map_sub,ι.norm_map,norm_sub_rev (V n)] at ht₁
  have hk := K_pos ha ha'
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  constructor
  · rintro Ax ⟨w,hw,hx,hritz⟩
    have hD : Function.invFun j (u 0) = w := by
      rw [← hw,Function.leftInverse_invFun Z.injective _]
    have hr (e : E) :
        ⟪Function.invFun j (ι (uh 0)),Function.invFun j (ι e)⟫ =
          ⟪Function.invFun j (u 0),Function.invFun j (ι e)⟫ := by
      rw [hD,L.energy_incl,L.energy_incl,hritz]
    have htest (e : E) : ⟪Ax,ι e⟫ =
        ⟪Function.invFun j (u 0),Function.invFun j (ι e)⟫ := by
      rw [hD,L.energy_incl,← L.conforming,hx]
    have hv := regular L.galerkin ev htest hr hn le_rfl
    rw [het] at hv
    have hf := he.1 Ax ⟨w,hw,hx,hritz⟩
    have hc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hreg (mul_pos hk hg).le) (norm_nonneg Ax)
    linarith only [hv,hf,hc,ht₁]
  · intro hp
    have hv := rough L.galerkin ev hp hn le_rfl
    rw [het] at hv
    have hf := he.2 hp
    have hc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrough hk.le) (norm_nonneg (u 0))
    linarith only [hv,hf,hc,ht₁]

-- claim: H7-t3-4@1
/-- Theorem 3.4, p. 16, for the L1 scheme (2.8) and the Dirichlet
problem (1.1). Both branches hold even at the first time step. The
comparison uses the two discrete grids directly. -/
theorem mesh_combined (L : Trial Z ι A κ h) (hd₀ : 0 < d) (hd : d ≤ 3)
    (r : WeakPDE α T j u) (ha : 0 < α) (ha' : α < 1)
    (s : L1Equation α τ n A v) (hτ : 0 < τ) (hn : 0 < n) (ht : τ * n ≤ T) :
    (∀ Ax, L.Smooth (u 0) Ax (v 0) →
      ‖u (τ*n)-ι (v n)‖ ≤ (K α * Gamma (1-α) + 43 * (shapeCost d κ)^2) *
        (τ * (τ*n)^(α-1) + h^2) * ‖Ax‖) ∧
    ((∀ w, ⟪v 0,w⟫ = ⟪u 0,ι w⟫) →
      ‖u (τ*n)-ι (v n)‖ ≤ (K α + spaceK α (shapeCost d κ)) *
        (τ * (τ*n)^(-1:ℝ) + h^2 * (τ*n)^(-α)) * ‖u 0‖) := by
  obtain ⟨h₁,h₂⟩ := L.grid hd₀ hd r ha ha' (s.scheme ha') hτ hn ht
  have hk := K_pos ha ha'
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  constructor
  · intro Ax hx
    exact (h₁ Ax hx).trans (combine_coefficients (by positivity)
      (by positivity) (by positivity) (by positivity) Ax)
  · intro hv
    exact (h₂ hv).trans (combine_coefficients hk.le (spaceK_nonneg ha ha' _)
      (by positivity) (by positivity) (u 0))

#print axioms mesh_spatial
#print axioms mesh_combined

end NonLocalLib.Application.H7Continue
