module

public import NonLocalLib.Application.F5PlaneRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive excess forces an interior maximum off the diagonal
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
    {L : ℝ}

def excess (f : H → ℝ) (L : ℝ) (x y : H) :=
  f x - f y - L*Real.sqrt ‖x-y‖ - 64*‖x‖^2

structure High (f : H → ℝ) (L : ℝ) (x y : H) : Prop where
  positive : 0 < excess f L x y
  left : ‖x‖ < 1/4
  right : ‖y‖ < 1/2
  apart : 0 < ‖x-y‖
  close : ‖x-y‖ < 1/16
  peak : ∀ a b : H, ‖a‖ < 1/2 → ‖b‖ < 1/2 →
    excess f L (x+a) (y+b) ≤ excess f L x y

theorem unit_control (ha : 0 ≤ α) (bound : ∀ z, |f z| ≤ gauge α z)
    (hx : ‖x‖ ≤ 1) : |f x| ≤ 2 := by
  have h := Real.rpow_le_rpow (norm_nonneg _) hx (show 0 ≤ 1+α by positivity)
  rw [Real.one_rpow] at h
  apply (bound x).trans
  unfold gauge
  linarith

theorem interior_pair (ha : 0 ≤ α) (bd : ∀ z, |f z| ≤ gauge α z)
    (hL : 16 ≤ L) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : 0 < excess f L x y) :
    ‖x‖ < 1/4 ∧ ‖y‖ < 1/2 ∧ 0 < ‖x-y‖ ∧ ‖x-y‖ < 1/16 := by
  have hp : 0 < ‖x-y‖ := by
    by_contra! hu
    have : x = y := sub_eq_zero.mp (norm_le_zero_iff.mp hu)
    subst y
    simp [excess] at h
    nlinarith
  have h1 := (abs_le.mp (unit_control ha bd hx)).2
  have h2 := (abs_le.mp (unit_control ha bd hy)).1
  have hl := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg ‖x-y‖)
  unfold excess at h
  have h3 : ‖x‖ < 1/4 := by nlinarith [Real.sqrt_nonneg ‖x-y‖]
  have hr : Real.sqrt ‖x-y‖ < 1/4 := by linarith [sq_nonneg ‖x‖]
  have ht : ‖x-y‖ < 1/16 := by
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg ‖x-y‖]
  have h4 : ‖y‖ < 1/2 := by
    have h5 := norm_add_le (y-x) x
    rw [sub_add_cancel,norm_sub_rev] at h5
    linarith
  exact ⟨h3,h4,hp,ht⟩

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem high_exists (ha : 0 ≤ α) (bd : ∀ z, |f z| ≤ gauge α z)
    (hf : Continuous f) (hL : 16 ≤ L) (hh : ‖h‖ ≤ 1)
    (h₀ : L*Real.sqrt ‖h‖ < f 0 - f h) :
    ∃ x y, High f L x y := by
  let K := closedBall (0:H) 1
  let U (a : H × H) := excess f L a.1 a.2
  have hc : IsCompact K := isCompact_closedBall _ _
  have h0 : ((0:H),h) ∈ K ×ˢ K := ⟨by simp [K],by simpa [K]⟩
  have hu : Continuous U := by unfold U excess; fun_prop
  obtain ⟨⟨x,y⟩,hm,p⟩ := (hc.prod hc).exists_isMaxOn ⟨_,h0⟩ hu.continuousOn
  have he : 0 < excess f L x y :=
    lt_of_lt_of_le (show 0 < U (0,h) by simpa [U,excess,sub_pos] using h₀) (p h0)
  obtain ⟨hx,hy,hd,hl⟩ := interior_pair ha bd hL
    (by simpa [K] using hm.1 : ‖x‖ ≤ 1) (by simpa [K] using hm.2 : ‖y‖ ≤ 1) he
  have shift {x y : H} (hx : ‖x‖ < 1/2) (hy : ‖y‖ < 1/2) : x+y ∈ K := by
    simp only [K,mem_closedBall,dist_zero_right]
    linarith [norm_add_le x y]
  exact ⟨x,y,he,hx,hy,hd,hl,fun a b ha hb =>
    p (show (x+a,y+b) ∈ K ×ˢ K from ⟨shift (by linarith) ha,shift hy hb⟩)⟩

end NonLocalLib.Application.F5.Planar
