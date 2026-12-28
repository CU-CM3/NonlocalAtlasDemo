module

public import NonLocalLib.Application.H7FifthCoercive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Deduction of every energy-space bound for the normalized fractional norm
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


namespace Energy

theorem poincare (L : Direction i m) (hs : s ∈ Ioo (0:ℝ) 1) (u : X) :
    ‖i u‖ ≤ ((1/s) / betaValue s (1-s)) * ‖L.frac hs.2 u‖ := by
  have hb := beta_pos (show s ∈ Ioc (0:ℝ) 1 from ⟨hs.1,hs.2.le⟩)
    (show 1-s ∈ Ioc (0:ℝ) 1 from ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩)
  have h := L.S.potential_bound hs.1 (L.frac hs.2 u)
  rw [L.recover hs,norm_smul,Real.norm_of_nonneg hb.le] at h
  apply (mul_le_mul_iff_right₀ hb).mp
  exact h.trans_eq (by field_simp)

-- claim: H7-t4-1@1
/-- In the norm of the unnormalized left fractional derivative, boundedness,
coercivity and both derivative inequalities follow from the pairing law. -/
theorem form_bounds (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (hs : s ∈ Ioo (1/2:ℝ) 1) (hc : 0 < c) (P : L.S.Paired Rgt.S)
    (sign : ∀ u, Rgt.d u = - L.d u) (h : Pairing a L Rgt hs.2 c)
    (hn : ∀ u, ‖u‖ = ‖L.frac hs.2 u‖)
    (hx : ∀ u v, ⟪L.x u,v⟫ + ⟪u,Rgt.x v⟫ = ⟪u,v⟫) :
    ∃ B F : ℝ, 0 ≤ F ∧ Oriented a L Rgt s c F ∧ Bounds a i B := by
  have hr := reverse_bound A' hs hc P sign h
  have hq := coerces A hs hc P sign h
  have hp := constant_pos hs hc
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  let F := max 1 (constant s c*c)
  let B := max (max 1 (constant s c)) (max (c*F) ((1/s)/betaValue s (1-s)))
  have h₁ : 1 ≤ F := le_max_left _ _
  have h₂ : ∀ v, ‖Rgt.frac hs.2 v‖ ≤ F * ‖v‖ := by
    intro v
    rw [hn]
    exact (hr v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine ⟨B,F,zero_le_one.trans h₁,⟨hs',P,hx,h,?_,h₂⟩,
    ⟨(le_max_left _ _).trans (le_max_left _ _),?_,?_,?_⟩⟩
  · intro u
    rw [hn]
    exact le_mul_of_one_le_left (norm_nonneg _) h₁
  · intro u
    rw [hn]
    exact (poincare L hs' u).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · intro u
    have hpos := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hq u)) hp
    rw [hn]
    exact (hq u).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hpos)
  · intro u v
    rw [h _ _,abs_mul,abs_neg,abs_of_pos hc]
    have hr' := (abs_real_inner_le_norm (L.frac hs.2 u) (Rgt.frac hs.2 v)).trans
      (mul_le_mul_of_nonneg_left (h₂ v) (norm_nonneg _))
    rw [← hn u] at hr'
    refine (mul_le_mul_of_nonneg_left hr' hc.le).trans ?_
    rw [show c*(‖u‖*(F*‖v‖)) = c*F*‖u‖*‖v‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)) (norm_nonneg _)

#print axioms form_bounds

end Energy

end NonLocalLib.Application.H7.Fifth
