module

public import NonLocalLib.Application.I6GradedEnergyIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal modes span the energy space densely for an injective pivot embedding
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


theorem total_horizontal [CompleteSpace F] (B : Base H F) (hinj : Function.Injective B.inc) :
    (Submodule.span ℝ (Set.range B.mode)).topologicalClosure = ⊤ := by
  let K := (Submodule.span ℝ (Set.range B.mode)).topologicalClosure
  let : CompleteSpace K :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  apply (Submodule.orthogonal_eq_bot_iff (K:=K)).mp
  rw [eq_bot_iff]
  intro v hv
  have h (i : ℕ) : B.mode i ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [Submodule.mem_bot]
  apply hinj
  rw [map_zero]
  apply B.basis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext i
  have he := (K.mem_orthogonal v).mp hv _ (h i)
  rw [B.weak] at he
  rw [B.basis.repr_apply_apply,FunLike.coe_zero]
  exact (mul_eq_zero.mp he).resolve_left (B.e_pos i).ne'

def generators (B : Base H F) (S : Scale s Y) : Set (Space F H Y) :=
  {z | ∃ r ∈ Icc (0:ℝ) Y, ∃ i : ℕ, z = atom B S r (B.mode i)}

def energy (B : Base H F) (S : Scale s Y) : Submodule ℝ (Space F H Y) :=
  (Submodule.span ℝ (generators B S)).topologicalClosure

instance energy_complete [CompleteSpace F] [CompleteSpace H] (B : Base H F) (S : Scale s Y) :
    CompleteSpace (energy B S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

end Cylinder

end NonLocalLib.Application.I6.Graded
