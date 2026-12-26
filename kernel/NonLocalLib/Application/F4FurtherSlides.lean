module

public import NonLocalLib.Application.F4FurtherMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, sliding a Gaussian with a variable quadratic tilt

An explicit smooth family produces lower contacts. Its positive radial
second difference grows quadratically in the exponent parameter while
the negative part only costs a linear factor. The free tilt recovers a
full-dimensional family of contact points.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open Real
variable {p R c : ℝ} {x y z : Space n} {u : Space n → ℝ}

def height (p : ℝ) := 147 * exp (121*p)

def G (p : ℝ) (x : X) := height p * exp (-p*‖x‖^2)

def slide (p : ℝ) (y : X) (c : ℝ) (x : X) := G p x - ‖x-y‖^2 - c

structure Contact (p : ℝ) (u : X → ℝ) (y : X) (c : ℝ) (x : X) : Prop where
  offset : 1 ≤ c
  loc : ‖x‖ < 12
  touch : slide p y c x = u x
  below : ∀ z, slide p y c z ≤ u z

theorem height_pos (p : ℝ) : 0 < height p := by unfold height; positivity

theorem G_pos (p : ℝ) (x : X) : 0 < G p x :=
  mul_pos (height_pos p) (exp_pos _)

theorem G_le (hp : 0 ≤ p) (x : X) : G p x ≤ height p := by
  exact mul_le_of_le_one_right (height_pos p).le (exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (sq_nonneg _)))

theorem G_form (p : ℝ) (x : X) : G p x = 147 * exp (p*(121-‖x‖^2)) := by
  rw [G,height,mul_assoc,← exp_add]
  ring_nf

theorem G_outer (hp : 10 ≤ p) (hx : 47/4 ≤ ‖x‖) : G p x < 1 := by
  rw [G_form,show p*(121-‖x‖^2) = -(p*(‖x‖^2-121)) by ring,exp_neg,← div_eq_mul_inv,
    div_lt_one (exp_pos _)]
  have hh : 16 ≤ ‖x‖^2-121 := by nlinarith
  nlinarith [add_one_le_exp (p*(‖x‖^2-121))]

theorem G_inner (hp : 10 ≤ p) (hx : ‖x‖ ≤ 11) : 147 ≤ G p x := by
  rw [G_form]
  have hh : 0 ≤ p*(121-‖x‖^2) := mul_nonneg (by linarith) (by nlinarith [norm_nonneg x])
  linarith [add_one_le_exp (p*(121-‖x‖^2))]

theorem slide_smooth (p : ℝ) (y : X) (c : ℝ) : ContDiff ℝ 2 (slide p y c) := by
  have hG : ContDiff ℝ 2 (G p : X → ℝ) :=
    contDiff_const.mul (contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp
  exact (hG.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sub contDiff_const

theorem slide_contact (hp : 10 ≤ p) (hu : ∀ z, 0 ≤ u z)
    (hl : ∀ z ∈ ball (0:X) 12, LowerSemicontinuousAt u z)
    (hz : ‖z‖ ≤ 11) (hz' : u z ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ x c, Contact p u y c x := by
  let v := slide p y 0 - u
  have hupper : UpperSemicontinuousOn v (closedBall 0 (47/4)) := by
    intro w hw
    have hw' : w ∈ ball (0:X) 12 :=
      closedBall_subset_ball (by norm_num : (47/4:ℝ) < 12) hw
    unfold v
    rw [sub_eq_add_neg]
    have h' : UpperSemicontinuousAt (slide p y 0) w :=
      (slide_smooth p y 0).continuous.continuousAt.upperSemicontinuousAt
    exact (h'.add (hl w hw').neg).upperSemicontinuousWithinAt _
  obtain ⟨x,hx,hM⟩ := hupper.exists_isMaxOn ⟨0,mem_closedBall_self (by norm_num)⟩
    (isCompact_closedBall _ _)
  have hnorm : ‖x‖ ≤ 47/4 := by simpa using hx
  have hval : 1 ≤ v x := by
    have hb : ‖z-y‖ ≤ 12 := by linarith [norm_sub_le z y]
    refine le_trans ?_ (hM (show z ∈ closedBall (0:X) (47/4) from
      mem_closedBall.mpr (by rw [dist_zero_right]; linarith)))
    simp only [v, Pi.sub_apply,slide]
    nlinarith [G_inner hp hz,norm_nonneg (z-y)]
  refine ⟨x,v x,hval,by linarith,?_,?_⟩
  · simp [slide,v]
  intro w
  by_cases hw : w ∈ closedBall (0:X) (47/4)
  · have := hM hw
    change v w ≤ v x at this
    simp only [v,Pi.sub_apply,slide] at this ⊢
    linarith
  have hw' : 47/4 < ‖w‖ := by simpa using hw
  have hbb := G_outer hp hw'.le
  unfold slide
  linarith [hu w,sq_nonneg ‖w-y‖]

theorem exp_pair (a : ℝ) : 2 + 4*a^2 ≤ exp (2*a) + exp (-(2*a)) := by
  have hh : 2*|a| ≤ |exp a - exp (-a)| := by
    rcases le_total 0 a with h|h
    · have h' := self_le_sinh_iff.mpr h
      rw [sinh_eq] at h'
      rw [abs_of_nonneg h]
      linarith [le_abs_self (exp a - exp (-a))]
    · have h' := self_le_sinh_iff.mpr (neg_nonneg.mpr h)
      rw [sinh_eq,neg_neg] at h'
      rw [abs_of_nonpos h]
      linarith [neg_le_abs (exp a - exp (-a))]
  have he := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq_abs,mul_pow,sq_abs] at he
  rw [two_mul,neg_add,exp_add,exp_add]
  have hc : exp a * exp (-a) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  nlinarith

theorem G_jump (hz : 2*p*‖z‖^2 ≤ 1) (x : X) :
    (2*p^2*⟪x,z⟫^2 - 2*p*‖z‖^2)*G p x ≤ G p (x+z)+G p (x-z)-2*G p x := by
  have h' := add_one_le_exp (-p*‖z‖^2)
  have he : 1/2 ≤ exp (-p*‖z‖^2) := by linarith
  have eq₁ : G p (x+z) = exp (-p*‖z‖^2)*exp (-(2*(p*⟪x,z⟫)))*G p x := by
    rw [G_form,G_form,norm_add_sq_real]
    rw [← exp_add,mul_left_comm _ (147:ℝ),← exp_add]
    ring_nf
  have eq₂ : G p (x-z) = exp (-p*‖z‖^2)*exp (2*(p*⟪x,z⟫))*G p x := by
    rw [G_form,G_form,norm_sub_sq_real]
    rw [← exp_add,mul_left_comm _ (147:ℝ),← exp_add]
    ring_nf
  rw [eq₁,eq₂,← add_mul,← sub_mul,← mul_add]
  apply mul_le_mul_of_nonneg_right _ (G_pos _ _).le
  have ha := mul_le_mul_of_nonneg_left (exp_pair (p*⟪x,z⟫)) (exp_pos (-p*‖z‖^2)).le
  have hb := mul_le_mul_of_nonneg_right he (sq_nonneg (p*⟪x,z⟫))
  linarith

theorem Contact.bounds (h : Contact p u y c x) (hu : ∀ z, 0 ≤ u z) :
    1 ≤ G p x ∧ u x ≤ G p x := by
  have ht := h.touch
  unfold slide at ht
  constructor <;> linarith [h.offset,hu x,sq_nonneg ‖x-y‖]

def strictSlide (p : ℝ) (x y : X) (c : ℝ) (w : X) :=
  slide p y c w - ‖w-x‖^2

theorem strict_smooth (p : ℝ) (x y : X) (c : ℝ) :
    ContDiff ℝ 2 (strictSlide p x y c) :=
  (slide_smooth p y c).sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)

theorem slide_jump (hp : 1 ≤ p) (hz : 2*p*‖z‖^2 ≤ 1) (hb : 1 ≤ G p x)
    (y : X) (c : ℝ) :
    2*p^2*⟪x,z⟫^2*G p x - 6*G p x*p*‖z‖^2 ≤
    slide p y c (x+z) + slide p y c (x-z) - 2*slide p y c x - 2*‖z‖^2 := by
  unfold slide
  rw [show x+z-y = x-y+z by abel,show x-z-y = x-y-z by abel,
    norm_add_sq_real,norm_sub_sq_real (x-y) z]
  linarith [G_jump hz x,mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hb hp)
    (sq_nonneg ‖z‖)]

#print axioms slide_contact
#print axioms slide_jump

end NonLocalLib.Application.F4.Weak
