module

public import NonLocalLib.Application.F4ContinueTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, an estimate uniform over the ellipticity class

The very small jumps see the patched quadratic penalties. At intermediate
distances simultaneous translation cancels the penalty. At larger distances
only the bounded data and integrability of the tails enter the estimate.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {u v q W k f g : Space n → ℝ} {K : Set (Space n → ℝ)}
  {a b x : Space n} {Ω S : Set (Space n)} {I : Operator n} {δ r M C : ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

structure Window (q : X → ℝ) (S : Set X) (x a b : X) (C δ : ℝ) : Prop where
  left : ball a δ ⊆ S
  right : ball b δ ⊆ S
  near : ∀ z, ‖z‖ < δ → |jump q a z| ≤ C * ‖z‖^2
  base : ∀ z, ‖z‖ < δ → |jump q x z| ≤ C * ‖z‖^2

theorem Window.middle (hw : Window q S x a b C δ) (h : MaxPair u v q S M a b)
    (hr : 0 < r) {z : X} (hz : ‖z‖ < δ) (hz' : r ≤ ‖z‖) :
    jump (matched u v q M r a b) 0 z ≤ jump q a z := by
  have hp := h.matched_together (hw.left (by simpa [mem_ball,dist_eq_norm] using hz :
    a+z ∈ ball a δ)) (hw.right (by simpa [mem_ball,dist_eq_norm] using hz)) hz'
  have hn := h.matched_together (hw.left (by simpa [mem_ball,dist_eq_norm] using hz :
    a+ -z ∈ ball a δ)) (hw.right (by simpa [mem_ball,dist_eq_norm] using hz))
    (show r ≤ ‖-z‖ by simpa)
  rw [jump,zero_add,zero_add,matched_center _ _ _ _ hr,jump]
  linarith

theorem Window.local_jump (hw : Window q S x a b C δ) (h : MaxPair u v q S M a b)
    (hr : 0 < r) {z : X} (hz : ‖z‖ < δ) :
    jump (matched u v q M r a b) 0 z - jump q x z ≤
      4*(M+1)*(if ‖z‖ < r then ‖z‖^2 else 0) + 2*C*‖z‖^2 := by
  have h₁ := (abs_le.mp (hw.near z hz)).2
  have h₂ := (abs_le.mp (hw.base z hz)).1
  split
  next hsmall =>
    rw [matched_small _ _ _ _ _ _ hsmall]
    linarith
  next hlarge =>
    linarith [hw.middle h hr hz (not_lt.mp hlarge)]

def remainder (u v q W : X → ℝ) (x a b : X) (M C r δ : ℝ) (z : X) :=
  4*(M+1)*small W r z + 2*C*small W δ z + outer u v q (tail W δ) x a b z

theorem Window.comparison (hw : Window q S x a b C δ) (h : MaxPair u v q S M a b)
    (hx : x ∈ S) (hq : Above q (u-v) x) (hC : 0 < C) (hM : 0 ≤ M)
    (hr : 0 < r) (hr' : r < δ) (hen : Envelope K W) (hk : k ∈ K) (z : X) :
    k z * jump (matched u v q M r a b) 0 z ≤ k z * jump q x z +
      remainder u v q W x a b M C r δ z := by
  rw [← sub_le_iff_le_add',← mul_sub]
  obtain ⟨hp,hle⟩ := (hen.kernels k hk).2.2 z
  by_cases hz : ‖z‖ < δ
  · have hh := hw.local_jump h hr hz
    refine (mul_le_mul_of_nonneg_left hh hp).trans
      ((mul_le_mul_of_nonneg_right hle ?_).trans_eq ?_)
    · split <;> positivity
    simp only [remainder,outer,tail,small,ite_eq_right hz.not_ge,ite_eq_left hz,zero_mul,add_zero]
    split <;> ring
  have hh := far_jump h hx hq hM hr (hr'.le.trans (not_lt.mp hz))
  refine (mul_le_mul_of_nonneg_left hh hp).trans
    ((mul_le_mul_of_nonneg_right hle (gap_nonneg _ _ _ _ _ _ _)).trans_eq ?_)
  simp [remainder,outer,tail,small,hz,not_lt.mp hz,(hr'.trans_le (not_lt.mp hz)).not_gt]

theorem remainder_int (hen : Envelope K W) (hu : Datum u) (hv : Datum v) (hδ : 0 < δ)
    (q : X → ℝ) (x a b : X) (M C r : ℝ) :
    Integrable (remainder u v q W x a b M C r δ) vol :=
  (((hen.int_small r).const_mul _).fun_add ((hen.int_small δ).const_mul _)).fun_add
    (outer_int hu hv (hen.int_tail hδ) q x a b)

theorem remainder_value (hen : Envelope K W) (hu : Datum u) (hv : Datum v) (hδ : 0 < δ)
    (q : X → ℝ) (x a b : X) (M C r : ℝ) :
    (∫ z, remainder u v q W x a b M C r δ z) =
      4*(M+1)*(∫ z, small W r z) + 2*C*(∫ z, small W δ z) +
        ∫ z, outer u v q (tail W δ) x a b z := by
  let h₁ := (hen.int_small r).const_mul (4*(M+1))
  let h₂ := (hen.int_small δ).const_mul (2*C)
  let h₃ := outer_int hu hv (hen.int_tail hδ) q x a b
  unfold remainder
  rw [integral_add (h₁.fun_add h₂) h₃,integral_add h₁ h₂,integral_const_mul,integral_const_mul]

theorem Window.estimate (hw : Window q S x a b C δ) (h : MaxPair u v q S M a b)
    (hx : x ∈ S) (hq : Above q (u-v) x) (hC : 0 < C) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hen : Envelope K W)
    (hu : Datum u) (hv : Datum v) (hi : Elliptic I K)
    (hU : UpperTests I u f Ω) (hV : LowerTests I v g Ω) (hs : S ⊆ Ω)
    (hq' : ContDiffOn ℝ 2 q S) :
    f a - g b ≤ plus K q x + (2*C*(∫ z, small W δ z) +
      ∫ z, outer u v q (tail W δ) x a b z) := by
  have hlim := (((hen.small_vanish.const_mul (4*(M+1))).add_const
    (2*C*(∫ z, small W δ z))).add_const (∫ z, outer u v q (tail W δ) x a b z)).const_add
    (plus K q x)
  rw [mul_zero,zero_add] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ)] with r hr hr'
  obtain ⟨ht,hd,hquad⟩ := tested_pair hu hv hi hU hV h hs hq' hr
    ((closedBall_subset_ball hr').trans hw.left) ((closedBall_subset_ball hr').trans hw.right)
  refine ht.trans (csSup_le (hen.nonempty.image _) ?_)
  rintro _ ⟨k,hk,rfl⟩
  have hmon := integral_mono (hen.integrable_member hd hquad hk)
    ((hen.integrable_member hq.data (quad_of_smooth hq.smooth) hk).fun_add
      (remainder_int hen hu hv hδ q x a b M C r))
    (hw.comparison h hx hq hC hM hr hr' hen hk)
  rw [integral_add (hen.integrable_member hq.data (quad_of_smooth hq.smooth) hk)
      (remainder_int hen hu hv hδ q x a b M C r),remainder_value hen hu hv hδ] at hmon
  exact hmon.trans (add_le_add (hen.member_le hq.data (quad_of_smooth hq.smooth) hk) le_rfl)

#print axioms Window.estimate

end NonLocalLib.Application.F4.Viscosity
