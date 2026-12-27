module

public import NonLocalLib.Application.I6GradedStateBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite tensor space on the graded partition with a zero top value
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
    {T : Board d h C N ι σ} {D : Slab B E s Y}

namespace Slab
variable (D : Slab B E s Y)

theorem lift_eq (hg : 0 < γ) (hM : 0 < M) {u v : ℕ → F}
    (he : ∀ j ≤ M, u j = v j) :
    D.lift γ M u = D.lift γ M v := by
  have hz (j : ℕ) (hj : j ≤ M) : (u-v) j = 0 := sub_eq_zero.mpr (he j hj)
  have h₀ : B.tensor s Y γ M (u-v) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [hz i hi'.le,hz (i+1) hi',Base.cell,Base.point,Base.velocity]
  have h := D.norm hg hM (u-v) (hz M le_rfl)
  rw [h₀,zero_div,map_sub] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

def pad (U : Submodule ℝ F) (M : ℕ) : (Fin M → U) →ₗ[ℝ] (ℕ → F) where
  toFun w k := if hk : k < M then (w ⟨k,hk⟩).val else 0
  map_add' u v := by ext k; by_cases hk : k < M <;> simp [hk]
  map_smul' r u := by ext k; by_cases hk : k < M <;> simp [hk]

def interpolate (γ : ℝ) (M : ℕ) (U : Submodule ℝ F) :=
  (D.lift γ M).comp (pad U M)

def product (γ : ℝ) (M : ℕ) (U : Submodule ℝ F) := LinearMap.range (D.interpolate γ M U)

theorem product_contains (hg : 0 < γ) (hM : 0 < M) (U : Submodule ℝ F) :
    D.TensorSpace γ M U (D.product γ M U) := by
  intro w hw hu
  let v : Fin M → U := fun i => ⟨w i,hu i⟩
  refine ⟨v,D.lift_eq hg hM ?_⟩
  intro k hk
  rcases hk.eq_or_lt with rfl|hlt
  · simp [pad,hw]
  simp [pad,hlt,v]

theorem product_minimal {V : Submodule ℝ E} (hV : D.TensorSpace γ M U V) :
    D.product γ M U ≤ V := by
  rintro _ ⟨v,rfl⟩
  apply hV _ (by simp [pad])
  intro k
  by_cases hk : k < M
  · simp [pad,hk]
  simp [pad,hk]

instance productFinite (γ : ℝ) (M : ℕ) (U : Submodule ℝ F) [FiniteDimensional ℝ U] :
    FiniteDimensional ℝ (D.product γ M U) :=
  Module.Finite.range _

end Slab

end NonLocalLib.Application.I6.Graded
