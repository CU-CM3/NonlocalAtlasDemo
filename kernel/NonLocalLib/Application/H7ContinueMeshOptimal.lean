module

public import NonLocalLib.Application.H7ContinueMeshDirichlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Nodal estimate and extension to every Poisson load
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


structure P1 (D : Dirichlet R S grad) (ι : E →ₗᵢ[ℝ] H)
    (A : E →ₗ[ℝ] E) (P J : H →ₗ[ℝ] E) (κ h : ℝ) where
  shape : 0 ≤ κ
  size : 0 < h
  mesh : Triangulation R κ h
  localBasis : Nodal mesh E
  conforming : ∀ y, ι y ∈ D.domain
  energy : ∀ (f : DirichletTest R) (z : E),
    ‖grad (ι z) - grad (D.represent (R.clip f.value f.value_cont))‖^2 =
      ∑ i, ∫ x in (mesh.elem i).cell, ‖localBasis.slope i z - f.grad x‖^2
  stiffness : Galerkin ι grad A
  project : ∀ x y, ⟪P x,y⟫ = ⟪x,ι y⟫
  inverse : ∀ x, A (J x) = P x

variable {D : Dirichlet R S grad}

theorem shape_nonneg (d : ℕ) (hκ : 0 ≤ κ) : 0 ≤ shapeCost d κ := by
  unfold shapeCost
  positivity

theorem P1.nodal_error (L : P1 D ι A P J κ h) (hd : d ≤ 3) (f : DirichletTest R) :
    ‖grad (S (D.source f)) - grad (ι (L.localBasis.interpolate f))‖ ≤
      shapeCost d κ * h * ‖D.source f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg (shape_nonneg _ L.shape) L.size.le) (norm_nonneg _))).mp
  rw [D.solve,norm_sub_rev,L.energy,mul_pow,D.source_sq]
  simp_rw [L.localBasis.on_cell]
  exact L.mesh.total f hd L.size

theorem P1.test (L : P1 D ι A P J κ h) (x : H) (z : E) :
    ⟪x,ι z⟫ = ⟪grad (S x),grad (ι z)⟫ := D.weak _ _ (L.conforming _)

theorem P1.orthogonal (L : P1 D ι A P J κ h) (x : H) (z : E) :
    ⟪grad (S x) - grad (ι (J x)),grad (ι z)⟫ = 0 := by
  rw [inner_sub_left,← L.stiffness,L.inverse,L.project,L.test,sub_self]

theorem P1.minimal (L : P1 D ι A P J κ h) (x : H) (z : E) :
    ‖grad (S x) - grad (ι (J x))‖ ≤ ‖grad (S x) - grad (ι z)‖ := by
  let r := grad (S x)-grad (ι (J x))
  have he : ⟪r,grad (S x)-grad (ι z)⟫ = ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_right,L.orthogonal,sub_zero]
    conv => rhs; arg 3; unfold r
    rw [inner_sub_right,L.orthogonal,sub_zero]
  change ‖r‖ ≤ _
  rcases (norm_nonneg r).eq_or_lt with h₀|h₀
  · rw [← h₀]
    exact norm_nonneg _
  apply (mul_le_mul_iff_right₀ h₀).mp
  rw [← sq,← he]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem P1.energy_bound (L : P1 D ι A P J κ h) (hd : d ≤ 3) (x : H) :
    ‖grad (S x) - grad (ι (J x))‖ ≤ shapeCost d κ * h * ‖x‖ := by
  let F := fun y => ‖grad (S x)-grad (S y)‖ + shapeCost d κ * h * ‖y‖
  let c := ‖grad (S x) - grad (ι (J x))‖
  have hc : Continuous F := (D.continuous_dist x).add (continuous_const.mul continuous_norm)
  have hh : range D.source ⊆ {y | c ≤ F y} := by
    rintro _ ⟨f,rfl⟩
    exact (L.minimal x (L.localBasis.interpolate f)).trans ((norm_sub_le_norm_sub_add_norm_sub
      _ (grad (S (D.source f))) _).trans (add_le_add le_rfl (L.nodal_error hd f)))
  have hy : c ≤ F x := closure_minimal hh (isClosed_le continuous_const hc) (D.dense_source x)
  simpa only [F,c,sub_self,norm_zero,zero_add] using hy

#print axioms P1.energy_bound

end NonLocalLib.Application.H7Continue
