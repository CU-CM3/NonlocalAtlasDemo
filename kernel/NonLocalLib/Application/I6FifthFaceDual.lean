module

public import NonLocalLib.Application.I6FifthOpposite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine duals on graph patches and uniform cell bounds
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet
variable (U : Sheet d)

def planeField (r : ℝ) (g : Plane d) : Field d where
  u x := r + ⟪g,x⟫
  grad _ := g
  Hess _ := 0
  first _ := ((innerSL ℝ g).hasFDerivAt).const_add r
  second x := hasFDerivAt_const g x
  smooth := continuous_const

structure Dual (U : Sheet d) (p : Plane d) where
  ψ : Plane d → ℝ
  cont : Continuous ψ
  support : U.supported ψ
  affine : ∀ (r : ℝ) (g : Plane d), U.select ψ (planeField r g) = r+⟪g,p⟫

variable {U} {p : Plane d} {h C : ℝ} {K : Reference.Chart d h}
    (D : Dual U p)

def Dual.reverse : Dual U.reverse p where
  ψ := D.ψ
  cont := D.cont
  support z hz ht := D.support z (neg_eq_zero.mp hz) ht
  affine r g := by rw [U.reverse_select,D.affine]

/-- This is a geometric size condition on the true face density.
The factor 2 pays for the quadratic vertical integration weight. -/
structure Fits (D : Dual U p) (K : Reference.Chart d h) (C : ℝ) : Prop where
  loc : EqOn K.loc id K.R.cell
  tube : U.tube 1 ⊆ K.R.cell
  level : ∀ x ∈ K.R.cell, 0 ≤ U.level x
  small : ‖U.v‖ ≤ h
  scale : ∀ z, 2 * (volume.real K.R.cell * |D.ψ z|) ≤ C

namespace Fits
variable {D} (H : Fits D K C)

include H in
theorem value_bound {x : Plane d} (hx : x ∈ K.R.cell) :
    ‖volume.real K.R.cell * U.mass D.ψ x‖ ≤ C := by
  have h₀ : 0 ≤ U.decay x := le_max_right _ _
  have h₁ : U.decay x ≤ 1 := max_le (sub_le_self _ (H.level x hx)) zero_le_one
  rw [mass,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg K.R.pos.le,
    Real.norm_of_nonneg h₀,Real.norm_of_nonneg zero_le_two,Real.norm_eq_abs]
  apply le_trans _ (H.scale (U.foot x))
  have h₂ := mul_le_of_le_one_left (abs_nonneg (D.ψ (U.foot x))) h₁
  linarith only [mul_le_mul_of_nonneg_left h₂ K.R.pos.le]

include H in
theorem flux_bound {x : Plane d} (hx : x ∈ K.R.cell) :
    ‖volume.real K.R.cell • U.flux D.ψ x‖ ≤ C*h := by
  have h₀ : 0 ≤ U.decay x := le_max_right _ _
  have h₁ : U.decay x ≤ 1 := max_le (sub_le_self _ (H.level x hx)) zero_le_one
  rw [flux,norm_smul,norm_smul,norm_mul,norm_neg,Real.norm_of_nonneg K.R.pos.le,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,← mul_assoc]
  apply mul_le_mul _ H.small (norm_nonneg _) (le_trans (by positivity) (H.scale (U.foot x)))
  apply le_trans _ (H.scale (U.foot x))
  have h₂ := mul_le_of_le_one_left (abs_nonneg (D.ψ (U.foot x))) (pow_le_one₀ h₀ h₁ (n := 2))
  linarith only [mul_le_mul_of_nonneg_left h₂ K.R.pos.le,
    mul_nonneg K.R.pos.le (abs_nonneg (D.ψ (U.foot x)))]

#print axioms flux_bound

end Fits

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
