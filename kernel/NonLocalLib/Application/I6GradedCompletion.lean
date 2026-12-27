module

public import NonLocalLib.Application.I6GradedSharedGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted Hilbert slab and density of the finite tensor modes

The completion is built from piecewise affine functions in the weighted product L² norm.
The horizontal base is still spectral. No identification with a domain-specific Sobolev
space or horizontal polygonal mesh is included in this construction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

variable {L : ℕ → ℝ} {w : ℕ → F} {n i j : ℕ}


variable [CompleteSpace F]

theorem mesh_dense (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc) :
    Dense {z : energy B S | ∃ (γ : ℝ) (M : ℕ) (A : Finset ℕ) (w : ℕ → ℕ → ℝ),
      0 < γ ∧ 0 < M ∧ (∀ i ∈ A, w i M = 0) ∧ z = put B S hinj γ M (B.assembly A w)} := by
  intro z
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_minimal _ isClosed_closure
    (show (z : Space F H Y) ∈ closure (Submodule.span ℝ (generators B S) : Set (Space F H Y))
      from z.property)
  intro x hx
  obtain ⟨f,hf,h⟩ := approximate B S hx
  apply mem_closure_of_tendsto hf
  apply Eventually.of_forall
  intro n
  obtain ⟨_,⟨A,a,ha,rfl⟩,he⟩ := h n
  refine ⟨_,⟨1,n+1,A,a,one_pos,Nat.succ_pos n,ha,rfl⟩,?_⟩
  exact (put_val B S hinj one_pos (Nat.succ_pos n) (B.assembly A a)).trans he

variable [CompleteSpace H]

def cylinder (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc) :
    Slab B (energy B S) s Y where
  order := S.order
  height := S.height
  J := (bottom S).comp (energy B S).subtypeL
  lift := put B S hinj
  bottom := by
    intro γ M hg hM w hw
    change bottom S (put B S hinj γ M w : Space F H Y) = _
    rw [put_val B S hinj hg hM]
    exact bottom_profile B S hg hM hw
  norm := by
    intro γ M hg hM w hw
    change ‖(put B S hinj γ M w : Space F H Y)‖^2 = _
    rw [put_val B S hinj hg hM]
    exact profile_norm B S hg hM hw
  total := mesh_dense B S hinj

#print axioms cylinder

end Cylinder

end NonLocalLib.Application.I6.Graded
