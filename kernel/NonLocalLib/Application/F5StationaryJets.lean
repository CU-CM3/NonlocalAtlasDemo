module

public import NonLocalLib.Application.F5StationarySigned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# F5, quadratic approximation of smooth touching functions
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

open InnerProductSpace

def firstJet (f : X → ℝ) (x : X) := (toDual ℝ X).symm (fderiv ℝ f x)

def secondJet (f : X → ℝ) (x : X) :=
  (toDual ℝ X).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)

theorem second_sym (hf : ContDiffAt ℝ 2 f x) : Sym (secondJet f x) := by
  intro y z
  rw [real_inner_comm (secondJet f x z) y]
  have hs (a d : X) : ⟪secondJet f x a,d⟫ = fderiv ℝ (fderiv ℝ f) x a d := toDual_symm_apply
  rw [hs,hs]
  exact hf.isSymmSndFDerivAt (by simp) y z

theorem second_trace (b : OrthonormalBasis (Fin n) ℝ X) (x : X) (f : X → ℝ) :
    tr b (secondJet f x) = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (secondJet f x (b i)) (b i)]
  exact toDual_symm_apply

def jetError (f : X → ℝ) (x : X) := f - test x (firstJet f x) (secondJet f x)

theorem error_deriv (hf : ContDiffAt ℝ 2 f x) (hy : DifferentiableAt ℝ f y) :
    fderiv ℝ (jetError f x) y =
      fderiv ℝ f y - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x (y-x) := by
  rw [jetError,fderiv_sub hy ((test_smooth _ _ _).differentiable one_ne_zero _)]
  ext v
  change fderiv ℝ f y v - fderiv ℝ (test x (firstJet f x) (secondJet f x)) y v =
    fderiv ℝ f y v - fderiv ℝ f x v - fderiv ℝ (fderiv ℝ f) x (y-x) v
  rw [test_deriv (second_sym hf),grad,inner_add_left]
  have hq : ⟪firstJet f x,v⟫ = fderiv ℝ f x v := toDual_symm_apply
  have hs : ⟪secondJet f x (y-x),v⟫ = fderiv ℝ (fderiv ℝ f) x (y-x) v := toDual_symm_apply
  rw [hq,hs,sub_add_eq_sub_sub]

theorem jet_error (hf : ContDiffAt ℝ 2 f x) (hx : f x = 0) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - test x (firstJet f x) (secondJet f x) y| ≤ ε * dist y x ^ 2 := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := hd.hasFDerivAt.isLittleO.def hε
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.eventually (by simp)).and he)
  filter_upwards [ball_mem_nhds x hδ] with y hy
  let K := closedBall x (dist y x)
  have hK : K ⊆ ball x δ := closedBall_subset_ball (mem_ball.mp hy)
  have h₁ (z : X) (hz : z ∈ K) : DifferentiableAt ℝ f z :=
    (hs z (hK hz)).1.differentiableAt (by norm_num)
  have h₂ (z : X) (hz : z ∈ K) : DifferentiableAt ℝ (jetError f x) z :=
    (h₁ z hz).sub ((test_smooth _ _ _).differentiable one_ne_zero _)
  have h₃ (z : X) (hz : z ∈ K) : ‖fderiv ℝ (jetError f x) z‖ ≤ ε*dist y x := by
    rw [error_deriv hf (h₁ z hz)]
    exact (hs z (hK hz)).2.trans (mul_le_mul_of_nonneg_left (by
      change ‖z-x‖ ≤ _
      rw [← dist_eq_norm]
      exact mem_closedBall.mp hz) hε.le)
  have h := (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_fderiv_le
    h₂ h₃ (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  have hz : jetError f x x = 0 := by simp [jetError,hx,test]
  rw [hz,sub_zero,Real.norm_eq_abs,← dist_eq_norm,mul_assoc,← pow_two] at h
  exact h

#print axioms jet_error

end NonLocalLib.Application.F5.ClassicalArea
