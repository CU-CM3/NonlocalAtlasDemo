module

public import NonLocalLib.Application.F5ImproveSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, uniform control of interface area at two fixed radii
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

theorem two_radii (n : ℕ) [NeZero n] (hη : η ∈ Ioc (0:ℝ) (1/16)) :
    ∃ d > (0:ℝ), ∀ ⦃b : OrthonormalBasis (Fin n) ℝ (Space n)⦄
      ⦃E : Set (Space n)⦄ ⦃e : Space n⦄ ⦃ε : ℝ⦄ (m : Approx b (ball 0 1) E),
      MeasurableSet E → Representative (ball 0 1) E → 0 ∈ frontier E → ‖e‖ = 1 →
      ε ≤ d → UnitBand E e ε →
      m.ratioArea 0 (3/4) ≤ 2*flatCost e ∧
      ∀ x ∈ frontier E, ‖x‖ ≤ 1/16 →
        m.ratioArea x (1/4) ≤ flatCost e + η*flatCost e/16 := by
  let u : Space n := EuclideanSpace.single ⟨0,NeZero.pos n⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hp := flat_positive hu
  obtain ⟨δ,hd,hh⟩ := flat_threshold (n:=n)
    (div_pos (mul_pos hη.1 hp) (by norm_num : (0:ℝ)<16))
  refine ⟨δ/8,div_pos hd.1 (by norm_num),?_⟩
  intro b E e ε m he hrep h₀ hunit hε h
  have hcomp := flatCost_eq hu hunit
  rw [hcomp] at hh hp
  constructor
  · have ho : closedBall (0:Space n) (3/4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
    have hx := hrep _ (mem_ball_self one_pos) h₀
    have hf : Flat E 0 e (3/4) δ := by
      intro y hy hy'
      rw [height,sub_zero]
      exact (h _ (ho hy) hy').trans (by linarith [hd.1])
    have hr := hh m he hunit (by norm_num) ho hx hf
    linarith [(abs_le.mp hr).2,mul_le_mul_of_nonneg_right hη.2 hp.le]
  intro x hx hn
  have ho : closedBall x (1/4) ⊆ ball 0 1 :=
    (closedBall_subset_closedBall (by norm_num : (1/4:ℝ) ≤ 9/20)).trans
      (small_overlap (by linarith))
  have hm : x ∈ closedBall x (1/4) := mem_closedBall_self (by norm_num)
  have hb := hrep x (ho hm) hx
  have hf : Flat E x e (1/4) δ := by
    intro y hy hy'
    have h₁ := abs_le.mp (h y (ho hy) hy')
    have h₂ := abs_le.mp (h x (ho hm) hx)
    rw [height,inner_sub_right,abs_le]
    constructor <;> linarith
  linarith [(abs_le.mp (hh m he hunit (by norm_num) ho hb hf)).2]

#print axioms two_radii

end NonLocalLib.Application.F5.ClassicalArea
