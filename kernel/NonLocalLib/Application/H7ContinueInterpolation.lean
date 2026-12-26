module

public import NonLocalLib.Application.H7ContinueShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Real interpolation error on each unit time step

The first decrement controls all the interpolation defects. Later
cells are compared with the preceding one, so the proof never
requires values beyond the final node.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Set Real

variable {α q T a b x : ℝ} {u : ℝ → ℝ} {n j : ℕ}

def line (u : ℝ → ℝ) (a x : ℝ) := u (a+1) + (a+1-x) * fall u a 1

theorem line_left (u : ℝ → ℝ) (a : ℝ) : line u a a = u a := by unfold line fall; ring

theorem line_right (u : ℝ → ℝ) (a : ℝ) : line u a (a+1) = u (a+1) := by simp [line]

/-- A positive maximum above the chord would force a positive
value at an endpoint by taking a symmetric pair about the maximizer. -/
theorem chord (hc : ContinuousOn u (Icc a (a+1)))
    (hm : ∀ s h, a ≤ s → 0 ≤ h → s+h+h ≤ a+1 → 0 ≤ bend u s h)
    (hx : x ∈ Icc a (a+1)) : u x ≤ line u a x := by
  let f := fun t => u t - line u a t
  have hf : ContinuousOn f (Icc a (a+1)) := by
    unfold f line
    exact hc.sub (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).mul
      continuousOn_const))
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hf
  refine sub_nonpos.mp ((hmax hx).trans ?_)
  let d := min (z-a) (a+1-z)
  have hd : 0 ≤ d := le_min (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)
  have hl : a ≤ z-d := le_sub_comm.mpr (min_le_left _ _)
  have hr : z+d ≤ a+1 := le_sub_iff_add_le'.mp (min_le_right _ _)
  have hh := hm (z-d) d hl hd (by linarith)
  unfold bend fall at hh
  rw [sub_add_cancel] at hh
  have hmid : 2 * f z ≤ f (z-d) + f (z+d) := by
    unfold f line
    linarith only [hh]
  rcases min_choice (z-a) (a+1-z) with he | he
  · have he₁ : f (z-d) = 0 := by
      rw [show z-d = a by unfold d; rw [he]; ring]
      simp [f, line_left]
    have he₂ : f (z+d) ≤ f z := hmax (show z+d ∈ Icc a (a+1) from ⟨by linarith [hz.1],hr⟩)
    linarith only [he₁,he₂,hmid]
  · have he₁ : f (z+d) = 0 := by
      rw [show z+d = a+1 by unfold d; rw [he]; ring]
      simp [f, line_right]
    have he₂ : f (z-d) ≤ f z := hmax (show z-d ∈ Icc a (a+1) from ⟨hl,by linarith [hz.2]⟩)
    linarith only [he₁,he₂,hmid]

theorem Shape.chord (h : Shape u T) (hc : ContinuousOn u (Icc 0 T))
    (ha : 0 ≤ a) (ha' : a+1 ≤ T) (hx : x ∈ Icc a (a+1)) :
    u x ≤ line u a x :=
  H7Continue.chord (hc.mono (Icc_subset_Icc ha ha'))
    (fun _ _ hs hl hlast => sub_nonneg.mpr
      (h.gap (ha.trans hs) (le_add_of_nonneg_right hl) hl (hlast.trans ha'))) hx

theorem Shape.previous (h : Shape u T) (hc : ContinuousOn u (Icc 0 T))
    (ha : 0 ≤ a) (ha' : a+1+1 ≤ T) (hx : x ∈ Icc a (a+1)) :
    line u (a+1) (x+1) - u (x+1) ≤ line u a x - u x := by
  let f := fun t => u t - u (t+1)
  have hf : ContinuousOn f (Icc a (a+1)) :=
    (hc.mono (Icc_subset_Icc ha (by linarith))).sub
      (hc.comp (continuousOn_id.add continuousOn_const)
        (fun s hs => ⟨by change 0 ≤ s+1; linarith [hs.1],
          by change s+1 ≤ T; linarith [hs.2]⟩))
  have hm (s l : ℝ) (hs : a ≤ s) (hl : 0 ≤ l) (hlast : s+l+l ≤ a+1) : 0 ≤ bend f s l := by
    have hd := h.curve (ha.trans hs) (le_add_of_nonneg_right zero_le_one) hl
      (show s+1+l+l ≤ T by linarith)
    unfold bend fall at hd ⊢
    unfold f
    rw [show s+1+l = s+l+1 by ring, show s+l+1+l = s+l+l+1 by ring] at hd
    linarith only [hd]
  have hh := H7Continue.chord hf hm hx
  unfold line fall f at hh
  unfold line fall
  linarith only [hh]

theorem Shape.extrapolate (h : Shape u T) (hc : ContinuousOn u (Icc 0 T))
    (ha : 0 ≤ a) (ha' : a+1+1 ≤ T) (hx : x ∈ Icc a (a+1)) :
    line u a x - u x ≤ (a+1-x) * bend u a 1 := by
  have hd := h.gap (ha.trans hx.1) hx.2 (sub_nonneg.mpr hx.2)
    (show a+1+(a+1-x) ≤ T by linarith [hx.1])
  have hh := h.chord hc (by linarith : 0 ≤ a+1) ha'
    (show a+1+(a+1-x) ∈ Icc (a+1) (a+1+1) from
      ⟨by linarith [hx.2],by linarith [hx.1]⟩)
  unfold fall at hd
  rw [add_sub_cancel] at hd
  unfold line fall at hh
  unfold line bend fall
  linarith only [hh,hd]

/-- A telescoping sequence of nonnegative bounds on cell defects. -/
def cost (u : ℝ → ℝ) : ℕ → ℝ
  | 0 => fall u 0 1
  | k+1 => bend u k 1

theorem Shape.cell (h : Shape u T) (hc : ContinuousOn u (Icc 0 T))
    (hj : (j:ℝ)+1 ≤ T) (hx : x ∈ Icc (j:ℝ) (j+1)) :
    0 ≤ line u j x - u x ∧ line u j x - u x ≤ (j+1-x) * cost u j := by
  refine ⟨sub_nonneg.mpr (h.chord hc (by positivity) hj hx), ?_⟩
  cases j with
  | zero =>
    simp only [Nat.cast_zero] at hx hj ⊢
    rw [line,cost]
    linarith only [h.dec (le_trans (le_refl _) hx.1) hx.2 hj]
  | succ j =>
    rw [Nat.cast_succ] at hx hj ⊢
    have hh : x-1 ∈ Icc (j:ℝ) (j+1) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have h₀ := h.previous hc (by positivity) hj hh
    rw [sub_add_cancel] at h₀
    apply h₀.trans
    rw [cost, show (j:ℝ)+1+1-x = j+1-(x-1) by ring]
    exact h.extrapolate hc (by positivity) hj hh

theorem Shape.cost_nonneg (h : Shape u T) (hj : (j:ℝ)+1 ≤ T) : 0 ≤ cost u j := by
  cases j with
  | zero =>
    rw [cost, fall]
    rw [Nat.cast_zero] at hj
    exact sub_nonneg.mpr (h.dec le_rfl (by norm_num) hj)
  | succ j =>
    rw [Nat.cast_succ] at hj
    exact sub_nonneg.mpr (h.gap (by positivity : 0 ≤ (j:ℝ)) (by linarith : (j:ℝ) ≤ j+1)
      zero_le_one hj)

theorem Shape.cost_decreasing (h : Shape u T) (hj : j ≤ n) (hn : (n:ℝ)+1 ≤ T) :
    cost u n ≤ cost u j := by
  cases j with
  | zero =>
    cases n with
    | zero => exact le_rfl
    | succ n =>
      rw [Nat.cast_succ] at hn
      have hx := h.gap (x := 0) (y := n) (b := 1) le_rfl (by positivity) zero_le_one
        (by linarith)
      have hy := h.dec (x := n+1) (by positivity) (le_add_of_nonneg_right zero_le_one) hn
      rw [cost, cost, bend]
      exact (sub_le_self _ (sub_nonneg.mpr hy)).trans hx
  | succ j =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.cast_succ] at hn
      exact h.curve (x := j) (y := n) (by positivity) (by exact_mod_cast Nat.le_of_succ_le_succ hj)
        zero_le_one hn

theorem sum_cost (u : ℝ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), cost u k) = 2 * cost u 0 - fall u n 1 := by
  induction n with
  | zero => simp [cost]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show cost u (n+1) = bend u n 1 from rfl, bend, Nat.cast_succ]
    ring

theorem Shape.total (h : Shape u T) (hn : (n:ℝ)+1 ≤ T) :
    (∑ k ∈ Finset.range (n+1), cost u k) ≤ 2 * cost u 0 := by
  rw [sum_cost]
  exact sub_le_self _ (sub_nonneg.mpr
    (h.dec (by positivity : 0 ≤ (n:ℝ)) (le_add_of_nonneg_right zero_le_one) hn))

theorem Mode.first_cost (h : Mode α q T u) (ha : 0 < α) (ha' : α < 1)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (ht : 1 ≤ T) : cost u 0 ≤ q * u 0 := by
  have hs := h.shape ha ha' hq h₀ (zero_le_one.trans ht)
  have hi : 0 ≤ ∫ x in (0:ℝ)..1, -memory α u 1 x := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hs.dec hx.1 hx.2 ht)) (rpow_nonneg (sub_nonneg.mpr hx.2) _))
  rw [intervalIntegral.integral_neg, neg_nonneg] at hi
  have he := h.eq 1 ⟨zero_lt_one,ht⟩
  rw [marchaud,one_rpow] at he
  rw [cost, fall,zero_add]
  linarith only [he, mul_nonpos_of_nonneg_of_nonpos ha.le hi,
    mul_le_mul_of_nonneg_left (hs.dec le_rfl zero_le_one ht) hq]

end NonLocalLib.Application.H7Continue
