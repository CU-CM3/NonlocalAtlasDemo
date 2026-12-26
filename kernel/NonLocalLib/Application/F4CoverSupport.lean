module

public import NonLocalLib.Application.F4CoverRoof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, second differences at a supporting plane

At a contact all second differences are nonpositive. At short
jumps their negatives dominate the one-sided deficit from the
supporting plane.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

structure Touch (u : X → ℝ) (x p : X) : Prop where
  contact : x ∈ contacts u
  affine : majorizes u x (u x) p

theorem Hyp.touch (hu : Hyp a b σ u f) (hx : x ∈ contacts u) :
    ∃ p, Touch u x p := by
  obtain ⟨p,hp⟩ := hu.plane (ball_subset_ball (by norm_num) hx.1)
  exact ⟨p,hx,by rw [hx.2]; exact hp⟩

def gapAt (u : X → ℝ) (x p z : X) := u x + ⟪p,z⟫ - u (x+z)

theorem Touch.near (h : Touch u x p) (hz : ‖z‖ ≤ 2) :
    x+z ∈ ball (0:X) 3 := by
  have hx : ‖x‖ < 1 := by simpa using h.contact.1
  rw [mem_ball,dist_zero_right]
  linarith [norm_add_le x z]

theorem Touch.below (h : Touch u x p) (hz : ‖z‖ ≤ 2) :
    u (x+z) ≤ u x + ⟪p,z⟫ := by
  have hh := (le_max_left _ _).trans (h.affine _ (h.near hz))
  rwa [add_sub_cancel_left] at hh

theorem Touch.jump_gap (h : Touch u x p) (hz : ‖z‖ ≤ 2) :
    gapAt u x p z ≤ -delta u x z := by
  have hh := h.below (z := -z) (by rwa [norm_neg])
  rw [← sub_eq_add_neg,inner_neg_right] at hh
  rw [gapAt,delta_eq]
  linarith

theorem Touch.nonpos (h : Touch u x p) (hu : Hyp a b σ u f) (z : X) :
    delta u x z ≤ 0 := by
  rcases le_or_gt ‖z‖ 2 with hz|hz
  · have hh : 0 ≤ gapAt u x p z := sub_nonneg.mpr (h.below hz)
    exact neg_nonneg.mp (hh.trans (h.jump_gap hz))
  have hx : ‖x‖ < 1 := by simpa using h.contact.1
  have h0 := (le_max_right _ _).trans
    (h.affine.self (ball_subset_ball (by norm_num) h.contact.1))
  have hs (w : X) (hw : 2 < ‖w‖) : u (x+w) ≤ 0 := by
    apply hu.exterior
    intro hh
    have hn : ‖x+w‖ < 1 := by simpa using hh
    have hd := norm_sub_le (x+w) x
    rw [add_sub_cancel_left] at hd
    linarith
  rw [delta_eq,sub_eq_add_neg x z]
  linarith [hs z hz, hs (-z) (by rwa [norm_neg])]

def raised (u : X → ℝ) (x p : X) (ε : ℝ) (y : X) :=
  u x + ⟪p,y-x⟫ + ε * ‖y-x‖^2

def cost (a b σ : ℝ) (u : X → ℝ) (x p : X) (δ ε : ℝ) :=
  integrand b a σ (patch u (raised u x p ε) x δ) x

theorem raised_smooth (u : X → ℝ) (x p : X) (ε : ℝ) :
    ContDiff ℝ 2 (raised u x p ε) :=
  (contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

theorem Touch.test (h : Touch u x p) (hu : Hyp a b σ u f)
    (hd : 0 < δ) (hb : closedBall x δ ⊆ ball (0:X) 1) (he : 0 < ε) :
    Integrable (cost a b σ u x p δ ε) ∧
    -f x ≤ (2-σ) * ∫ z, cost a b σ u x p δ ε z := by
  refine hu.tests _ h.contact.1 _ hd hb _ (raised_smooth u x p ε).contDiffOn
    (by simp [raised]) ?_
  intro y hy hy'
  have hy'' := (le_max_left _ _).trans
    (h.affine y (ball_subset_ball (by norm_num) (hb (mem_closedBall.mpr hy.le))))
  exact hy''.trans_lt (lt_add_of_pos_right _ (mul_pos he
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy')))))

#print axioms Touch.test

end NonLocalLib.Application.F4.ABP
