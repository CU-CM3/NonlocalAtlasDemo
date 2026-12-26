module

public import NonLocalLib.Application.H7ContinueMeshEnergy
public import NonLocalLib.Application.H7ContinueMeshOptimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Construction of the L² projection and Ritz initialization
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

/-- The same conforming linear trial functions in the energy and
L² spaces. Their gradient is constant on each simplex. The energy
identity evaluates the norm in the energy space by integrating
the two gradients cell by cell. -/
structure Trial (Z : EnergySpace R j) (ι : E →ₗᵢ[ℝ] H)
    (A : E →ₗ[ℝ] E) (κ h : ℝ) where
  shape : 0 ≤ κ
  size : 0 < h
  mesh : Triangulation R κ h
  localBasis : Nodal mesh E
  incl : E →ₗ[ℝ] G
  conforming : ∀ z, j (incl z) = ι z
  energy : ∀ (f : DirichletTest R) (z : E),
    ‖incl z - Function.invFun j (Z.represent (R.clip f.value f.value_cont))‖^2 =
      ∑ i, ∫ x in (mesh.elem i).cell, ‖localBasis.slope i z - f.grad x‖^2
  stiffness : ∀ v z, ⟪A v,z⟫ = ⟪incl v,incl z⟫

variable {Z : EnergySpace R j}

theorem Trial.energy_incl (L : Trial Z ι A κ h) (z : E) :
    Function.invFun j (ι z) = L.incl z := by
  rw [← L.conforming,Function.leftInverse_invFun Z.injective _]

theorem Trial.galerkin (L : Trial Z ι A κ h) :
    Galerkin ι (Function.invFun j) A := by
  intro v z
  rw [L.stiffness,L.energy_incl,L.energy_incl]

theorem Trial.injective (L : Trial Z ι A κ h) : Function.Injective A := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  have he := L.stiffness z z
  rw [hz,inner_zero_left,real_inner_self_eq_norm_sq] at he
  have hh : L.incl z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  apply ι.injective
  rw [← L.conforming,hh,map_zero,map_zero]

variable [FiniteDimensional ℝ E] [CompleteSpace H]

def projection (ι : E →ₗᵢ[ℝ] H) : H →ₗ[ℝ] E :=
  ι.toContinuousLinearMap.adjoint.toLinearMap

theorem projection_eq (x : H) (z : E) : ⟪projection ι x,z⟫ = ⟪x,ι z⟫ :=
  ι.toContinuousLinearMap.adjoint_inner_left z x

def Trial.riesz (L : Trial Z ι A κ h) : H →ₗ[ℝ] E :=
  (LinearEquiv.ofBijective A ⟨L.injective,LinearMap.surjective_of_injective L.injective⟩).symm.toLinearMap.comp
    (projection ι)

theorem Trial.inverse (L : Trial Z ι A κ h) (x : H) : A (L.riesz x) = projection ι x := by
  let e := LinearEquiv.ofBijective A ⟨L.injective,LinearMap.surjective_of_injective L.injective⟩
  exact e.apply_symm_apply _

theorem Trial.ritz (L : Trial Z ι A κ h) {v : G} {x : H} {z : E}
    (hv : ∀ w, ⟪x,j w⟫ = ⟪v,w⟫)
    (hz : ∀ y, ⟪L.incl z,L.incl y⟫ = ⟪v,L.incl y⟫) : z = L.riesz x := by
  apply L.injective
  apply ext_inner_right ℝ
  intro y
  rw [L.inverse,projection_eq,L.stiffness,hz,← L.conforming,hv]

theorem projection_unique {x : H} {z : E} (hz : ∀ y, ⟪z,y⟫ = ⟪x,ι y⟫) :
    z = projection ι x := ext_inner_right ℝ fun y => (hz y).trans (projection_eq _ _).symm

#print axioms Trial.ritz
#print axioms projection_unique

end NonLocalLib.Application.H7Continue
