module

public import NonLocalLib.Application.H7ContinueMeshLink
public import NonLocalLib.Application.H7ContinueMeshPDE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Full-space grid versus the conforming polygonal grid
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

/-- The Ritz condition for the trial function z and the continuous
datum y, whose weak negative Laplacian is x. -/
def Trial.Smooth (L : Trial Z ι A κ h) (y x : H) (z : E) : Prop :=
  ∃ v, j v = y ∧ (∀ w, ⟪x,j w⟫ = ⟪v,w⟫) ∧
    ∀ w, ⟪L.incl z,L.incl w⟫ = ⟪v,L.incl w⟫

theorem Trial.grid (L : Trial Z ι A κ h) (hd₀ : 0 < d) (hd : d ≤ 3)
    (r : WeakPDE α T j u) (ha : 0 < α) (ha' : α < 1)
    (s : Scheme α (factor α τ) n A v) (hτ : 0 < τ) (hn : 0 < n) (ht : τ * n ≤ T) :
    (∀ Ax, L.Smooth (u 0) Ax (v 0) →
      ‖u (τ*n)-ι (v n)‖ ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * ‖Ax‖ +
        43 * (shapeCost d κ)^2 * h^2 * ‖Ax‖) ∧
    ((∀ w, ⟪v 0,w⟫ = ⟪u 0,ι w⟫) →
      ‖u (τ*n)-ι (v n)‖ ≤ K α * (τ * (τ*n)^(-1:ℝ)) * ‖u 0‖ +
        spaceK α (shapeCost d κ) * (h^2 * (τ*n)^(-α)) * ‖u 0‖) := by
  have g := L.model hd₀ hd
  obtain ⟨X,Y,a⟩ := g.positive.grid ha ha' (factor_pos ha' hτ) (u 0)
  have he := r.errors a hτ hn ht
  constructor
  · rintro Ax ⟨w,hw,hx,hritz⟩
    have h₀ := (poisson_weak (j := j) (u 0) Ax).mpr ⟨w,hw,hx⟩
    exact triangle (he.1 Ax h₀) (g.smooth_grid a s h₀ (L.ritz hx hritz) hn)
  · intro hv
    exact triangle he.2 (g.rough_grid a s (projection_unique hv) hn hτ)

#print axioms Trial.grid

end NonLocalLib.Application.H7Continue
