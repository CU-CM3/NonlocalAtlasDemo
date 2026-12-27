module

public import NonLocalLib.Application.I6GradedModalClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing polygonal profiles as elements of the completed energy space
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

theorem atom_mem (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (hr : r ∈ Icc (0:ℝ) Y) (v : F) : atom B S r v ∈ energy B S := by
  let K := (energy B S).comap (insert B S r)
  have hc : IsClosed (K : Set F) :=
    (Submodule.isClosed_topologicalClosure _).preimage (insertL B S r).continuous
  have hs : Submodule.span ℝ (Set.range B.mode) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.le_topologicalClosure (Submodule.span ℝ (generators B S))
      (Submodule.subset_span ⟨r,hr,i,rfl⟩)
  have hv : v ∈ (Submodule.span ℝ (Set.range B.mode)).topologicalClosure := by
    rw [total_horizontal B hinj]
    exact Submodule.mem_top
  exact closure_minimal (show (Submodule.span ℝ (Set.range B.mode) : Set F) ⊆ K from hs) hc hv

theorem profile_mem (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (hg : 0 < γ) (hM : 0 < M) (w : ℕ → F) :
    profile B S (level Y γ M) M w ∈ energy B S := by
  rw [profile,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro k hk
  have h := Finset.mem_range.mp hk
  exact Submodule.sub_mem _
    (atom_mem B S hinj (level_range S.height hg hM h) (difference _ k w))
    (atom_mem B S hinj (level_range S.height hg hM h.le) (difference _ k w))

def put (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (γ : ℝ) (M : ℕ) : (ℕ → F) →ₗ[ℝ] energy B S :=
  if h : 0 < γ ∧ 0 < M then
    (profile B S (level Y γ M) M).codRestrict _ (profile_mem B S hinj h.1 h.2)
  else 0

theorem put_val (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (hg : 0 < γ) (hM : 0 < M) (w : ℕ → F) :
    (put B S hinj γ M w : Space F H Y) = profile B S (level Y γ M) M w := by
  rw [put,dite_eq_left (And.intro hg hM)]
  rfl

end Cylinder

end NonLocalLib.Application.I6.Graded
