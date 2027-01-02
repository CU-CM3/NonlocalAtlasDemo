module

public import NonLocalLib.Application.A7BallRadial
public import NonLocalLib.Application.A7RadialData
public import NonLocalLib.Application.A7NeumannLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · A strictly positive interaction on all differences of the ball
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

def cutoff (x : Space) := max 0 (min 1 (3-‖x‖))
def density (a : ℝ) (x : Space) := p a (q x)*cutoff x

structure Realizes (a c : ℝ) (J : Space → ℝ) : Prop where
  tuned : Tuned a
  pos : 0 < c
  law : TestLaw J
  inside : ∀ x ∈ Ω, ∀ y ∈ Ω, J (x-y) = c * raw a x y

variable {a c : ℝ} {J : Space → ℝ}

theorem Tuned.polynomial_pos (ha : Tuned a) (x : Space) : 1 ≤ p a (q x) := by
  unfold p
  nlinarith [sq_nonneg (q x-1),mul_nonneg ha.pos.le (q_nonneg x)]

theorem cutoff_one {x : Space} (hx : ‖x‖ ≤ 2) : cutoff x = 1 := by
  rw [cutoff,min_eq_left (by linarith : 1 ≤ 3-‖x‖),max_eq_right zero_le_one]

theorem realize : ∃ a c J, Realizes a c J := by
  obtain ⟨a,ha⟩ := root
  have hr : Radial (density a) := by
    intro x y h
    unfold density cutoff
    rw [radial_q _ _ h,h]
  have hc : HasCompactSupport (density a) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 3)
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    apply hx
    rw [density,cutoff,max_eq_left ((min_le_right _ _).trans (by linarith)),mul_zero]
  have hn : ∀ x, 0 ≤ density a x := fun x => mul_nonneg (zero_le_one.trans
    (ha.polynomial_pos x)) (le_max_left _ _)
  let e : Space := (EuclideanSpace.basisFun (Fin 5) ℝ) 0
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.1 0
  have hp : 0 < density a e := by
    rw [density,cutoff_one (by linarith : ‖e‖ ≤ 2),mul_one]
    exact zero_lt_one.trans_le (ha.polynomial_pos e)
  obtain ⟨c,hc',hJ⟩ := Fifth.normalize hr (by unfold density p cutoff; fun_prop) hc hn
    (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)) hp
  refine ⟨a,c,_,ha,hc',hJ,?_⟩
  intro x hx y hy
  rw [Ω,mem_ball,dist_zero_right] at hx hy
  have hb : ‖x-y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  simp only [density,cutoff_one hb,mul_one,raw]

theorem Realizes.lower (hJ : Realizes a c J) (x) (hx : x ∈ Ω) (y) (hy : y ∈ Ω) :
    c ≤ J (x-y) := by
  rw [hJ.inside x hx y hy]
  exact le_mul_of_one_le_right hJ.pos.le (hJ.tuned.polynomial_pos (x-y))

end NonLocalLib.Application.A7.Threshold
