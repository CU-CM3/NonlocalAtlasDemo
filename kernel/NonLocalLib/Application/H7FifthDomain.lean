module

public import NonLocalLib.Application.H7FifthNormalized

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The underlying homogeneous derivative space with fractional energy norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}
namespace Interval


/-- The translation and multiplication identities used to build a
one-dimensional homogeneous derivative space. -/
structure Axis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  S : Slide H
  R : Slide H
  e : H
  x : H →L[ℝ] H
  y : H →L[ℝ] H
  plus : ∀ v, y v = v - x v
  short : ∀ v, ‖x v‖ ≤ ‖v‖
  short' : ∀ v, ‖y v‖ ≤ ‖v‖
  paired : S.Paired R
  horizontal : ∀ u v, ⟪x u,v⟫ + ⟪u,y v⟫ = ⟪u,v⟫
  translate : ∀ t, 0 ≤ t → ∀ v, S.move t (x v) = x (S.move t v) - t • S.move t v
  translate' : ∀ t, 0 ≤ t → ∀ v, R.move t (y v) = y (R.move t v) - t • R.move t v
  primitive : ∀ v, S.potential 1 v + R.potential 1 v = ⟪v,e⟫ • e
  mean : ∀ v, ⟪S.potential 1 v + x v,e⟫ = ⟪v,e⟫

namespace Axis
variable (G : Axis H) (hs : s ∈ Ioo (0:ℝ) 1)

def zeroMean := LinearMap.ker (innerSL ℝ G.e).toLinearMap

omit [CompleteSpace H] in
theorem mean_iff (v : H) : v ∈ G.zeroMean ↔ ⟪v,G.e⟫ = 0 := by
  change ⟪G.e,v⟫ = 0 ↔ _
  rw [real_inner_comm]

def weight (hs : s ∈ Ioo (0:ℝ) 1) :=
  (G.S.op (sub_pos.mpr hs.2)).comp G.zeroMean.subtype

def domain (hs : s ∈ Ioo (0:ℝ) 1) := (G.weight hs).range

def iso : G.zeroMean ≃ₗ[ℝ] G.domain hs :=
  LinearEquiv.ofBijective (G.weight hs).rangeRestrict (by
    constructor
    · intro x y h
      exact Subtype.ext (G.S.injective ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩ (congrArg Subtype.val h))
    · rintro ⟨z,⟨x,hx⟩⟩
      exact ⟨x,Subtype.ext hx⟩)

def slope := G.zeroMean.subtype.comp (G.iso hs).symm.toLinearMap

theorem slope_zero (u : G.domain hs) : ⟪G.slope hs u,G.e⟫ = 0 :=
  (G.mean_iff _).mp ((G.iso hs).symm u).property

theorem slope_onto (v : H) (hv : ⟪v,G.e⟫ = 0) : ∃ u, G.slope hs u = v :=
  ⟨G.iso hs ⟨v,(G.mean_iff v).mpr hv⟩,congrArg Subtype.val ((G.iso hs).symm_apply_apply _)⟩

theorem weighted_slope (u : G.domain hs) : G.S.potential (1-s) (G.slope hs u) = (u:H) :=
  congrArg Subtype.val ((G.iso hs).apply_symm_apply u)

def embed := (G.S.op one_pos).comp (G.slope hs)

theorem embed_eq (u : G.domain hs) : G.embed hs u = G.S.potential 1 (G.slope hs u) := rfl

theorem embed_eq' (u : G.domain hs) : G.embed hs u = G.R.potential 1 (-G.slope hs u) := by
  have h := G.primitive (G.slope hs u)
  rw [G.slope_zero,zero_smul,add_eq_zero_iff_eq_neg] at h
  change G.embed hs u = G.R.op one_pos (-G.slope hs u)
  rw [map_neg]
  exact h

#print axioms weighted_slope
#print axioms embed_eq'

end Axis

end Interval

end NonLocalLib.Application.H7.Fifth
