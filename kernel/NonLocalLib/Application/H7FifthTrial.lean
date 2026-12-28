module

public import NonLocalLib.Application.H7FifthEvolution
public import Mathlib.Analysis.InnerProductSpace.Dual
public import NonLocalLib.Application.H7SideResidual

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Finite-dimensional trial space and the two initializations in Theorem 4.1
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7Continue
open Real Filter Topology Set
open scoped RealInnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {α τ t s r p C D : ℝ} {n k m : ℕ}
  {A : E →ₗ[ℝ] E} {w x y : E} {U : ℕ → E}
open NonLocalLib.Application.H7.OneSided
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X} {B : ℝ}

/-- A choice of coordinates for a conforming trial space equipped with its L² norm.
In particular, no coordinate orthogonality in the energy space is imposed. -/
structure TrialSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : X →ₗ[ℝ] H) (V : Submodule ℝ X) where
  inject : E →ₗ[ℝ] X
  embed : E →ₗᵢ[ℝ] H
  same : ∀ x, i (inject x) = embed x
  spans : LinearMap.range inject = V

namespace TrialSpace

variable (G : TrialSpace E i V)

theorem member (x : E) : G.inject x ∈ V := by
  apply G.spans.le
  exact LinearMap.mem_range.mpr ⟨x,rfl⟩

theorem injective : Function.Injective G.inject := by
  intro x y he
  apply G.embed.injective
  rw [← G.same,← G.same,he]

variable [FiniteDimensional ℝ E]

def represent (q : X →ₗ[ℝ] E →ₗ[ℝ] ℝ) : X →ₗ[ℝ] E where
  toFun x := (InnerProductSpace.toDual ℝ E).symm
    (LinearMap.toContinuousLinearMap (q x))
  map_add' x y := by
    apply ext_inner_right ℝ
    intro z
    rw [inner_add_left,InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply]
    change q (x+y) z = q x z + q y z
    rw [map_add,LinearMap.add_apply]
  map_smul' r x := by
    apply ext_inner_right ℝ
    intro z
    rw [RingHom.id_apply,real_inner_smul_left,InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    change q (r • x) z = r * q x z
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem represent_eq (q : X →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u : X) (y : E) :
    ⟪represent q u,y⟫ = q u y := by
  exact InnerProductSpace.toDual_symm_apply

/-- Discrete Galerkin operator from the full, possibly nonsymmetric form. -/
def discrete (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E :=
  represent (a.compl₁₂ G.inject G.inject)

/-- Orthogonal projection, with values in trial coordinates. -/
def project : H →ₗ[ℝ] E := represent ((innerₗ H).compl₂ G.embed.toLinearMap)

/-- The load associated to an energy vector, without assuming that it belongs
to the domain of the strong operator. -/
def load (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) : X →ₗ[ℝ] E :=
  represent (a.compl₂ G.inject)

theorem discrete_eq (x y : E) : ⟪G.discrete a x,y⟫ = a (G.inject x) (G.inject y) :=
  represent_eq _ _ _

theorem project_eq (f : H) (y : E) : ⟪G.project f,y⟫ = ⟪f,G.embed y⟫ :=
  represent_eq _ _ _

theorem load_eq (u : X) (y : E) : ⟪G.load a u,y⟫ = a u (G.inject y) :=
  represent_eq _ _ _

#print axioms discrete_eq
#print axioms project_eq

end TrialSpace

namespace TrialSpace

/-- The image of the conforming finite element space in the pivot Hilbert space. -/
abbrev image (i : X →ₗ[ℝ] H) (V : Submodule ℝ X) := LinearMap.range (i.comp V.subtype)

def coord (hi : Function.Injective i) (V : Submodule ℝ X) : V ≃ₗ[ℝ] image i V :=
  LinearEquiv.ofBijective (i.comp V.subtype).rangeRestrict <| by
    constructor
    · intro x y h
      apply Subtype.ext
      exact hi (congrArg Subtype.val h)
    · intro z
      rcases z.property with ⟨x,hx⟩
      exact ⟨x,Subtype.ext hx⟩

def canonical (hi : Function.Injective i) (V : Submodule ℝ X) :
    TrialSpace (image i V) i V where
  inject := V.subtype.comp (coord hi V).symm.toLinearMap
  embed := (image i V).subtypeₗᵢ
  same x := congrArg Subtype.val ((coord hi V).apply_symm_apply x)
  spans := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ((coord hi V).symm y).property
    · intro hx
      refine ⟨coord hi V ⟨x,hx⟩,?_⟩
      change ((coord hi V).symm (coord hi V ⟨x,hx⟩)).val = x
      rw [LinearEquiv.symm_apply_apply]

#print axioms canonical

end TrialSpace

namespace TrialSpace

variable (G : TrialSpace E i V) [FiniteDimensional ℝ E]

theorem positive (K : Bounds a i B) {x : E} (hx : x ≠ 0) :
    0 < ⟪G.discrete a x,x⟫ := by
  rw [G.discrete_eq]
  have hm := norm_pos_iff.mpr ((map_ne_zero_iff _ G.injective).mpr hx)
  have hp := (pow_pos hm 2).trans_le (K.lower (G.inject x))
  exact pos_of_mul_pos_right hp K.nonneg

theorem accretive (K : Bounds a i B) : Accretive (G.discrete a) := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  exact (G.positive K hx).le

theorem bijective (K : Bounds a i B) : Function.Bijective (G.discrete a) := by
  have hi : Function.Injective (G.discrete a) := by
    intro x y he
    by_contra hne
    have hp := G.positive K (sub_ne_zero.mpr hne)
    rw [map_sub,he,sub_self,inner_zero_left] at hp
    exact lt_irrefl _ hp
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

theorem project_embed (x : E) : G.project (G.embed x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [G.project_eq,G.embed.inner_map_map]

theorem orthogonal (f : H) (x : E) : ⟪f-G.embed (G.project f),G.embed x⟫ = 0 := by
  rw [inner_sub_left,G.embed.inner_map_map,G.project_eq,sub_self]

theorem project_norm (f : H) : ‖G.project f‖ ≤ ‖f‖ := by
  rcases (norm_nonneg (G.project f)).eq_or_lt with h|h
  · exact h.symm.trans_le (norm_nonneg _)
  apply (mul_le_mul_iff_left₀ h).mp
  rw [← sq,← real_inner_self_eq_norm_sq,G.project_eq]
  have hh := abs_real_inner_le_norm f (G.embed (G.project f))
  rw [G.embed.norm_map] at hh
  exact (le_abs_self _).trans hh

#print axioms accretive
#print axioms bijective
#print axioms orthogonal
#print axioms project_norm

end TrialSpace

namespace TrialSpace

variable (G : TrialSpace E i V) [FiniteDimensional ℝ E]

variable (K : Bounds a i B)

/-- Ritz projection defined by the full coercive form. -/
def ritz : X →ₗ[ℝ] E :=
  (LinearEquiv.ofBijective (G.discrete a) (G.bijective K)).symm.toLinearMap.comp (G.load a)

theorem ritz_load (u : X) : G.discrete a (G.ritz K u) = G.load a u :=
  (LinearEquiv.ofBijective (G.discrete a) (G.bijective K)).apply_symm_apply _

theorem ritz_eq (u : X) (y : E) : a (G.inject (G.ritz K u)) (G.inject y) = a u (G.inject y) := by
  rw [← G.discrete_eq,G.ritz_load,G.load_eq]

theorem ritz_member (u : X) {v : X} (hv : v ∈ V) :
    a (G.inject (G.ritz K u)) v = a u v := by
  obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp (G.spans.ge hv)
  exact G.ritz_eq K u y

theorem ritz_unique (u : X) (x : E)
    (hv : ∀ v ∈ V, a (G.inject x) v = a u v) : G.ritz K u = x := by
  apply (G.bijective K).1
  apply ext_inner_right ℝ
  intro y
  rw [G.ritz_load,G.load_eq,G.discrete_eq,hv _ (G.member y)]

theorem ritz_inject (x : E) : G.ritz K (G.inject x) = x :=
  G.ritz_unique K _ _ fun _ _ => rfl

-- claim: H7-t4-1@1
/-- For data in the operator domain, the discrete operator applied to the Ritz
projection is the orthogonal projection of the strong load. -/
theorem strong_data {u : X} {f : H} (hu : ∀ y, a u y = ⟪f,i y⟫) :
    G.discrete a (G.ritz K u) = G.project f := by
  apply ext_inner_right ℝ
  intro y
  rw [G.ritz_load,G.load_eq,hu,G.same,G.project_eq]

theorem strong_bound {u : X} {f : H} (hu : ∀ y, a u y = ⟪f,i y⟫) :
    ‖G.discrete a (G.ritz K u)‖ ≤ ‖f‖ := by
  rw [G.strong_data K hu]
  exact G.project_norm _

theorem response_ritz (P : Response a i V) (f : H) :
    G.inject (G.ritz K (P.u f)) = P.uh f := by
  have h := P.member f
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (G.spans.ge h)
  have he : G.ritz K (P.u f) = x := by
    apply G.ritz_unique
    intro v hv
    rw [hx,P.test _ _ hv,P.weak]
  rw [he,hx]

#print axioms strong_data
#print axioms response_ritz

end TrialSpace

end NonLocalLib.Application.H7.Fifth
