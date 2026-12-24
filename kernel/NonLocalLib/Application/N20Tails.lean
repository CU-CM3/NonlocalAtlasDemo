module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered subspace corrections

The head of the list has index zero. A decomposition at a :: S is
a vector in a, followed by a decomposition of the remaining vector
over S. Its cost is the sum of squared projections of the strict
tails, exactly in that order. We use the energy inner product.
-/

@[expose] public section
noncomputable section
open Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.XZ

abbrev Block (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {K : Submodule ℝ E // K.HasOrthogonalProjection}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def P (a : Block E) : E →L[ℝ] E :=
  let := a.property
  a.val.starProjection

def Q (a : Block E) : E →L[ℝ] E := 1 - P a

lemma projected (a : Block E) (v : E) : P a v ∈ a.val := by
  let := a.property
  exact a.val.starProjection_apply_mem v

lemma fixed {a : Block E} {v : E} (hv : v ∈ a.val) : P a v = v := by
  let := a.property
  exact a.val.starProjection_eq_self_iff.mpr hv

lemma perp (a : Block E) (u : E) {v : E} (hv : v ∈ a.val) :
    ⟪Q a u,v⟫ = 0 := by
  let := a.property
  exact a.val.starProjection_inner_eq_zero u v hv

lemma pythagoras (a : Block E) (w : E) :
    ‖Q a w‖^2 + ‖P a w‖^2 = ‖w‖^2 := by
  have h := norm_add_sq_real (Q a w) (P a w)
  rw [perp a _ (projected _ _), show Q a w + P a w = w from sub_add_cancel _ _] at h
  linarith

lemma split (a : Block E) (x y z : E) (h : y ∈ a.val) :
    ‖Q a x - z‖^2 + ‖P a (x - (y+z))‖^2 = ‖x - (y+z)‖^2 + ‖P a z‖^2 := by
  have w : Q a x - z = Q a (x - (y+z)) - P a z := by
    change x - P a x - z = x - (y+z) - P a (x - (y+z)) - P a z
    rw [map_sub,map_add,fixed h]
    abel
  rw [w,norm_sub_sq_real,perp a _ (projected _ _)]
  linarith only [pythagoras a (x-(y+z))]

def total : List (Block E) → Submodule ℝ E
  | [] => ⊥
  | a :: l => a.val ⊔ total l

def Cost : List (Block E) → E → ℝ → Prop
  | [], v, c => v = 0 ∧ c = 0
  | a :: l, v, c => ∃ y ∈ a.val, ∃ z t, y + z = v ∧ Cost l z t ∧ ‖P a z‖^2 + t = c

lemma attainable {l : List (Block E)} {v : E} (h : v ∈ total l) :
    ∃ c, Cost l v c := by
  induction l generalizing v with
  | nil => exact ⟨0,h,rfl⟩
  | cons a l ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨t,ht⟩ := ih hz
    exact ⟨_,y,hy,z,t,rfl,ht,rfl⟩

lemma nonnegative {l : List (Block E)} {v : E} {c : ℝ} (h : Cost l v c) : 0 ≤ c := by
  induction l generalizing v c with
  | nil => exact h.2.ge
  | cons a l ih =>
    obtain ⟨y,hy,z,t,rfl,ht,rfl⟩ := h
    exact add_nonneg (sq_nonneg _) (ih ht)

/-- Apply the complements in traversal order, starting with the head. -/
def sweep : List (Block E) → E →L[ℝ] E
  | [] => 1
  | a :: l => sweep l ∘L Q a

lemma lower {l : List (Block E)} {v : E} {c : ℝ} (h : Cost l v c) (x : E) :
    ‖sweep l x‖^2 ≤ ‖x-v‖^2 + c := by
  induction l generalizing v c x with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    simp [sweep]
  | cons a l ih =>
    obtain ⟨y,hy,z,t,rfl,ht,rfl⟩ := h
    rw [sweep,comp_apply]
    linarith only [ih ht (Q a x),split a x y z hy,sq_nonneg ‖P a (x-(y+z))‖]

open scoped InnerProduct
variable [CompleteSpace E]

lemma self (a : Block E) : (Q a)† = Q a := by
  let := a.property
  exact (show IsSelfAdjoint (Q a) from
    (IsSelfAdjoint.one _).sub (isSelfAdjoint_starProjection a.val))

/-- An extremizing decomposition for the image of I − F† F. -/
lemma witness (l : List (Block E)) (x : E) :
    ∃ c, Cost l (x - (adjoint (sweep l)) (sweep l x)) c ∧
      ‖sweep l x‖^2 = ‖(adjoint (sweep l)) (sweep l x)‖^2 + c := by
  induction l generalizing x with
  | nil =>
    refine ⟨0,?_⟩
    simp [sweep,Cost]
  | cons a l ih =>
    obtain ⟨t,ht,eq⟩ := ih (Q a x)
    let y := (adjoint (sweep l)) (sweep l (Q a x))
    rw [sweep,adjoint_comp,self,comp_apply,comp_apply]
    refine ⟨‖P a (Q a x - y)‖^2 + t, ⟨P a x + P a y,
      a.val.add_mem (projected _ _) (projected _ _), Q a x - y,t,?_,ht,rfl⟩,?_⟩
    · change P a x + P a y + (x - P a x - y) = x - (y - P a y)
      abel
    · have op : P a (Q a x) = 0 := by
        change P a (x - P a x) = 0
        rw [map_sub,fixed (projected _ _),sub_self]
      rw [map_sub,op,zero_sub,norm_neg,eq]
      change ‖y‖^2 + t = ‖Q a y‖^2 + _
      linarith only [pythagoras a y]

end NonLocalLib.Application.N20.XZ
