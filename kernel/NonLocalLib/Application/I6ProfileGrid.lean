module
public import NonLocalLib.Application.I6ProfileSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · an intrinsic description of the conforming tensor space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Cylinder
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable {t r : ℝ}

def Interpolated (W : Submodule ℝ H) (Y γ : ℝ) (M : ℕ) (f : ℝ → H) : Prop :=
  ∃ u : ℕ → H, (∀ i, u i ∈ W) ∧ u M = 0 ∧ ∀ i < M,
    let a := level Y γ M i
    let b := level Y γ M (i+1)
    EqOn f (fun t => Base.point a b t (u i) (u (i+1))) (Icc a b)

variable [CompleteSpace F] [CompleteSpace H]

-- claim: I6-t5-3@1
/-- Characterization of (5.5) by actual horizontal traces, linearly
interpolated in the extended dimension. Both directions include all
nodes and the homogeneous top condition. -/
theorem grid_iff (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (hg : 0 < γ) (hM : 0 < M) (U : Submodule ℝ F) (z : energy B S) :
    z ∈ gridSpace B S hinj γ M U ↔
      Interpolated (U.map B.inc.toLinearMap) Y γ M (path (z : Space F H Y) s) := by
  constructor
  · rintro ⟨v,rfl⟩
    let u := Slab.pad U M v
    have h0 : u M = 0 := by simp [u,Slab.pad]
    have hu (i : ℕ) : u i ∈ U := by
      by_cases hi : i < M
      · simp [u,Slab.pad,hi]
      simp [u,Slab.pad,hi]
    refine ⟨fun i => B.inc (u i),fun i => ⟨_,hu i,rfl⟩,by simp only [h0,map_zero],
      fun i hi => ?_⟩
    exact put_on_layer B S hinj hg hM h0 hi
  rintro ⟨u,hu,h0,hg'⟩
  choose w hw he using hu
  have he' (i) : B.inc (w i) = u i := he i
  have ht : w M = 0 := hinj (by rw [he',h0,map_zero])
  have eq : z = put B S hinj γ M w := by
    apply path_injective B S hinj
    suffices heq : EqOn (path (z : Space F H Y) s)
        (path (put B S hinj γ M w : Space F H Y) s)
        (Icc (level Y γ M 0) (level Y γ M M)) by
      rwa [level_zero hg,level_top hM] at heq
    apply glue_paths hM
    intro i hi
    have h := put_on_layer B S hinj hg hM ht hi
    simp only [he'] at h
    exact (hg' i hi).trans h.symm
  rw [eq]
  exact (cylinder B S hinj).product_contains hg hM U w ht hw

#print axioms grid_iff

end NonLocalLib.Application.I6.Graded.Cylinder
