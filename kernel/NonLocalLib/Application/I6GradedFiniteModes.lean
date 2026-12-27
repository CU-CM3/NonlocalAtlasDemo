module

public import NonLocalLib.Application.I6GradedGridAtom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining traces with different finite mode supports on one grid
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


def extend (A : Finset ℕ) (a : ℕ → ℕ → ℝ) (i k : ℕ) := if i ∈ A then a i k else 0

theorem extend_top {A : Finset ℕ} {a : ℕ → ℕ → ℝ} (ha : ∀ i ∈ A, a i M = 0) (i : ℕ) :
    extend A a i M = 0 := by
  unfold extend
  split
  · exact ha _ ‹_›
  rfl

theorem extend_assembly (B : Base H F) {A D : Finset ℕ} (a : ℕ → ℕ → ℝ) (h : A ⊆ D) :
    B.assembly D (extend A a) = B.assembly A a := by
  funext k
  unfold Base.assembly Base.series
  rw [← Finset.sum_subset h (f:=fun i => extend A a i k • B.mode i)
    (fun i _ hi => by simp [extend,hi])]
  exact Finset.sum_congr rfl (fun i hi => by simp [extend,hi])

def nodes (B : Base H F) (M : ℕ) : Submodule ℝ (ℕ → F) where
  carrier := {w | ∃ A : Finset ℕ, ∃ a : ℕ → ℕ → ℝ, (∀ i ∈ A, a i M = 0) ∧ w = B.assembly A a}
  zero_mem' := by
    refine ⟨∅,0,by simp,?_⟩
    funext k
    simp [Base.assembly,Base.series]
  add_mem' := by
    rintro _ _ ⟨A,a,ha,rfl⟩ ⟨D,b,hb,rfl⟩
    refine ⟨A ∪ D,fun i k => extend A a i k + extend D b i k,fun i _ => ?_,?_⟩
    · simp only [extend_top ha,extend_top hb,add_zero]
    rw [← extend_assembly B a (Finset.subset_union_left (s₂:=D)),
      ← extend_assembly B b (Finset.subset_union_right (s₁:=A))]
    funext k
    simp [Base.assembly,Base.series,add_smul,Finset.sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨A,a,ha,rfl⟩
    refine ⟨A,fun i k => c * a i k,fun i hi => by simp only [ha i hi,mul_zero],?_⟩
    funext k
    simp [Base.assembly,Base.series,Finset.smul_sum,smul_smul]

def placed (B : Base H F) (S : Scale s Y) (M : ℕ) : Submodule ℝ (Space F H Y) :=
  (nodes B M).map (profile B S (level Y 1 M) M)

end Cylinder

end NonLocalLib.Application.I6.Graded
