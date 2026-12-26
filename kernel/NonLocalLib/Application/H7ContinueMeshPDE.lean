module

public import NonLocalLib.Application.H7ContinueMeshEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Weak Caputo equation and the full-space comparison grid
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

/-- Equation (1.1) tested against arbitrary elements of D(A).
Here w has L² representative j w and weak negative Laplacian x.
Only scalar Caputo derivatives are needed, also for rough data. -/
structure WeakPDE (α T : ℝ) (j : G →L[ℝ] H) (u : ℝ → H) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  test : ∀ (w : G) (x : H), (∀ z, ⟪x,j z⟫ = ⟪w,z⟫) →
    ∃ d : ℝ → ℝ, (∀ t ∈ Ioc 0 T, HasDerivAt (fun s => ⟪j w,u s⟫) (d t) t) ∧
      (∀ t ∈ Ioc 0 T, IntervalIntegrable (fun s => kernel α t s * d s) volume 0 t) ∧
      (∀ t ∈ Ioc 0 T, caputo α t d + ⟪x,u t⟫ = 0)

variable [CompleteSpace H] [CompleteSpace G]

theorem eigen_weak (he : Eigen (poisson j) e μ) :
    ∃ w, j w = e ∧ ∀ z, ⟪μ • e,j z⟫ = ⟪w,z⟫ := by
  refine ⟨μ • j.adjoint e,?_,?_⟩
  · apply ext_inner_right ℝ
    intro x
    rw [map_smul,real_inner_smul_left,← j.adjoint_inner_right,j.adjoint_inner_left]
    exact (he.2 x).symm
  intro z
  rw [real_inner_smul_left,real_inner_smul_left,j.adjoint_inner_left]

theorem WeakPDE.coefficient (r : WeakPDE α T j u)
    (h : IdealGrid α (factor α τ) (poisson j) (u 0) X Y)
    (he : Eigen (poisson j) e μ)
    (hτ : 0 < τ) (hn : 0 < n) (ht : τ * n ≤ T) :
    |⟪e,u (τ*n)-X n⟫| ≤ K α * (τ * (τ*n)^(-1:ℝ)) * |⟪e,u 0⟫| ∧
    |⟪e,u (τ*n)-X n⟫| ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * |μ * ⟪e,u 0⟫| := by
  obtain ⟨w,hw,hx⟩ := eigen_weak he
  obtain ⟨d,hd,hi,hc⟩ := r.test w (μ • e) hx
  rw [hw] at hd
  simp only [real_inner_smul_left] at hc
  rw [inner_sub_right]
  refine scalar_time (v := fun k => ⟪e,X k⟫) (u := fun s => ⟪e,u s⟫) (du := d)
    h.order h.subunit he.1.le hτ ht (continuousOn_const.inner r.cont) hd hi hc
    (by rw [h.initial]) ?_ hn le_rfl
  intro k _
  apply (recurrence h.subunit τ (fun l => ⟪e,X l⟫) (μ * ⟪e,X (k+1)⟫) k).mp
  rw [← mul_assoc]
  exact h.mode he k

theorem WeakPDE.errors (r : WeakPDE α T j u)
    (h : IdealGrid α (factor α τ) (poisson j) (u 0) X Y)
    (hτ : 0 < τ) (hn : 0 < n) (ht : τ * n ≤ T) :
    (∀ Ax, poisson j Ax = u 0 →
      ‖u (τ*n)-X n‖ ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * ‖Ax‖) ∧
    (‖u (τ*n)-X n‖ ≤ K α * (τ * (τ*n)^(-1:ℝ)) * ‖u 0‖) := by
  have hk := K_pos h.order h.subunit
  have hg := Gamma_pos_of_pos (sub_pos.mpr h.subunit)
  refine ⟨?_,h.inv.transfer (by positivity) fun _ _ he => (r.coefficient h he hτ hn ht).1⟩
  intro Ax hx
  apply h.inv.transfer (by positivity)
  intro e μ he
  have eh := he.2 Ax
  rw [hx] at eh
  rw [eh]
  exact (r.coefficient h he hτ hn ht).2

#print axioms WeakPDE.errors

end NonLocalLib.Application.H7Continue
