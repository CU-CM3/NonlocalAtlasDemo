module
public import NonLocalLib.Application.I6PhysicalProduct
public import NonLocalLib.Application.I6ProjectedDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · identification of the weak state and Galerkin equations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Form
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

variable (D : Form T B A)
open Cylinder
local notation "H₀" => Lp ℝ 2 (baseVol T)
local notation "Z₀" => Space F (Lp ℝ 2 (baseVol T)) Y

variable [CompleteSpace F] {S : Scale s Y}
local notation "E₀" => Cylinder.energy B S

def bilinear (S : Scale s Y) (z w : Cylinder.energy B S) : ℝ :=
  ∫ y in (0:ℝ)..Y, D.layer s (z : Z₀) (w : Z₀) y

omit [CompleteSpace F] in
theorem bilinear_eq (ha : 1 ≤ A) (hsym : D.Symmetric) (z w : E₀) :
    D.bilinear S z w = ⟪z,w⟫ :=
  D.cylinder_form ha hsym S _ _

/-- The state equation tests the physical form against the entire cylinder
with zero lateral and top traces. The base load is an L² function. -/
def StateEquation (S : Scale s Y) (r : H₀) (z : Cylinder.energy B S) : Prop :=
  ∀ φ, D.bilinear S z φ = ⟪r,path (φ : Z₀) s 0⟫

def DiscreteEquation (S : Scale s Y) (V : Submodule ℝ (Cylinder.energy B S))
    (r : H₀) (z : Cylinder.energy B S) : Prop :=
  z ∈ V ∧ ∀ φ ∈ V, D.bilinear S z φ = ⟪r,path (φ : Z₀) s 0⟫

-- claim: I6-t5-3@1
/-- Weak formulation (4.3) for an L² load. The full symmetric diffusion
and reaction appear in the integral and the test trace is evaluated at zero. -/
theorem state_iff (ha : 1 ≤ A) (hsym : D.Symmetric) (r : H₀) (z : E₀) :
    D.StateEquation S r z ↔ z = (cylinder B S (D.injective ha)).J.adjoint r := by
  let J := (cylinder B S (D.injective ha)).J
  have h (φ : E₀) : ⟪r,path (φ : Z₀) s 0⟫ = ⟪J.adjoint r,φ⟫ := by
    rw [J.adjoint_inner_left,path_bottom S]
    rfl
  constructor
  · intro hz
    apply ext_inner_right ℝ
    intro φ
    exact (D.bilinear_eq ha hsym z φ).symm.trans ((hz φ).trans (h φ))
  rintro rfl φ
  exact (D.bilinear_eq ha hsym _ _).trans (h φ).symm

-- claim: I6-t5-3@1
/-- Equation (5.6) with the entire bilinear form of the typeset text,
for any conforming closed subspace, in particular the tensor grid. -/
theorem discrete_iff (ha : 1 ≤ A) (hsym : D.Symmetric) (V : Submodule ℝ E₀)
    [V.HasOrthogonalProjection] (r : H₀) (z : E₀) :
    D.DiscreteEquation S V r z ↔
      z = extension (cylinder B S (D.injective ha)).J V r := by
  let J := (cylinder B S (D.injective ha)).J
  have h (φ : E₀) (hφ : φ ∈ V) : ⟪r,path (φ : Z₀) s 0⟫ = ⟪extension J V r,φ⟫ := by
    rw [extension_weak J r _ hφ,path_bottom S]
    rfl
  constructor
  · rintro ⟨hz,hw⟩
    have hx := V.sub_mem hz (extension_mem J V r)
    have ht := (D.bilinear_eq ha hsym z _).symm.trans ((hw _ hx).trans (h _ hx))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((inner_sub_left _ _ _).trans (sub_eq_zero.mpr ht)))
  rintro rfl
  exact ⟨extension_mem J V r,fun φ hφ => (D.bilinear_eq ha hsym _ _).trans (h φ hφ).symm⟩

#print axioms bilinear_eq
#print axioms state_iff
#print axioms discrete_iff

end NonLocalLib.Application.I6.Graded.Fifth.Form
