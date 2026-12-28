module

public import NonLocalLib.Application.E7FifthBoxes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Passing through the weak limits in Section 4.2

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
Only scalar tests on bounded rectangles are required. The initial
regularization respects local upper bounds, as for a positive
unit-mass convolution of shrinking support, with optional truncation.
No assumption about exponential decay enters the definition.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

def LocalData (f g : E → ℝ) (η : ℝ) :=
  ∀ x : E, ∀ B : ℝ, (∀ y, ‖x-y‖ ≤ η → f y ≤ B) → g x ≤ B

structure FromRegularized (s c k L : ℝ) (U : ℝ → E → ℝ) : Prop where
  space : ∀ t, 0 < t → Integrable (U t)
  time : ∀ S : Set E, MeasurableSet S → ∀ R, S ⊆ closedBall (0:E) R →
    ContinuousOn (fun t => ∫ x in S, U t x) (Ioi 0)
  weak : ∀ l t, 0 < l → l < t → ∀ S : Set E, MeasurableSet S →
    ∀ R, S ⊆ closedBall (0:E) R → ∀ η : ℝ, 0 < η →
    ∃ δ μ W, δ ≤ η ∧ μ ≤ η ∧ Smooth s c k δ μ L W ∧
      LocalData (U 0) (W 0) η ∧ |box U l t S - box W l t S| ≤ η

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem initial_approx (ha : 0 < a) (hA : 0 < A)
    (h₀ : ∀ z, U 0 z ≤ A * exp (-a*‖z‖)) (hi : LocalData (U 0) (W 0) η) (x : E) :
    W 0 x ≤ A * exp (a*η) * exp (-a*‖x‖) := by
  apply hi
  intro y hy
  rw [mul_assoc,← exp_add]
  apply (h₀ _).trans
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left ((norm_sub_norm_le _ _).trans hy) ha.le]

theorem weak_box (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a)
    (hA : 0 < A) (hC : Speed E s c k a A L C) (hU : FromRegularized s c k L U)
    (h₀ : ∀ z, U 0 z ≤ A * exp (-a*‖z‖)) (hl : 0 < l) (ht : l < t)
    (hm : MeasurableSet S) (hS : S ⊆ closedBall (0:E) R) :
    box U l t S ≤ (t-l)*(exp (C*t)*(A * (∫ x in S, exp (-a*‖x‖)))) := by
  let F := fun η : ℝ => (t-l)*(exp (C*t)*(
    (A * exp (a*η)) * (∫ x in S, exp (-a*‖x‖)) + volume.real S * (η*(1+R^2)))) + η
  have hF : Continuous F := by unfold F; fun_prop
  suffices h : box U l t S ≤ F 0 by simpa [F] using h
  refine ge_of_tendsto (hF.continuousAt.continuousWithinAt (s:=Ioi 0)) ?_
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, exp (a*η) < 2 := by
    have he' : Continuous (fun x : ℝ => exp (a*x)) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds
      (he'.continuousAt.eventually (gt_mem_nhds (show exp (a*0) < 2 by simp)))
  filter_upwards [self_mem_nhdsWithin,he] with η hη hη'
  have hp : 0 < η := hη
  obtain ⟨δ,μ,W,_,hμ,hW,hi,hbox⟩ := hU.weak _ _ hl ht _ hm _ hS η hp
  have hb : A * exp (a*η) ≤ 2*A := by
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hη'.le hA.le
  apply le_trans (b:=box W l t S + η)
  · linarith only [(le_abs_self _).trans hbox]
  exact add_le_add_left
    (box_upper hs hc hk ha (by positivity) hb hp hμ hC hW
      (initial_approx ha hA h₀ hi) hl.le ht hm hS) _

#print axioms weak_box

end NonLocalLib.Application.E7Fifth
