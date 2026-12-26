module

public import NonLocalLib.Application.H7ContinueParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Transferring the comparison inequalities to time

The normalized spectral parameter is x=t^α. Its increments are
nonnegative and decrease, and their decreases also decrease. The
composition argument below needs no third derivative of a solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set

variable {α q T M x y b c : ℝ} {u : ℝ → ℝ}

theorem Shape.gap_mono (h : Shape u M) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hxb : x+b ≤ M) (hyc : y+c ≤ M) :
    fall u y c ≤ fall u x b := by
  apply (h.gap hx hxy hc hyc).trans
  exact sub_le_sub_left (h.dec (by linarith) (by linarith) hxb) _

/-- The second difference increases with its step length. -/
theorem Shape.curve_length (h : Shape u M) (hx : 0 ≤ x)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hxb : x+b+b ≤ M) : bend u x c ≤ bend u x b := by
  have h₁ := h.gap (x := x+c) (y := x+c+c) (b := b-c)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have h₂ := h.gap (x := x+c) (y := x+c+b) (b := b-c)
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold fall at h₁ h₂
  rw [show x+c+(b-c) = x+b by ring, show x+c+c+(b-c) = x+c+b by ring] at h₁
  rw [show x+c+(b-c) = x+b by ring, show x+c+b+(b-c) = x+b+b by ring] at h₂
  unfold bend fall
  linarith only [h₁,h₂]

theorem decreasing_of_slope {f f' : ℝ → ℝ} (hxy : x ≤ y)
    (hf : ContinuousOn f (Icc x y))
    (hd : ∀ t ∈ Ioo x y, HasDerivAt f (f' t) t)
    (hs : ∀ t ∈ Ioo x y, f' t ≤ 0) : f y ≤ f x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f f' hlt hf hd
  have h := hs t ht
  rw [e, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at h
  exact sub_nonpos.mp h

theorem increment_decay (ha : 0 < α) (ha' : α < 1) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hb : 0 ≤ b) : (y+b)^α - y^α ≤ (x+b)^α - x^α := by
  refine decreasing_of_slope (f := fun t => (t+b)^α - t^α)
    (f' := fun t => α*(t+b)^(α-1) - α*t^(α-1)) hxy ?_ ?_ ?_
  · exact ((continuousOn_id.add continuousOn_const).rpow_const (fun _ _ => Or.inr ha.le)).sub
      (continuousOn_id.rpow_const (fun _ _ => Or.inr ha.le))
  · intro t ht
    have ht' := hx.trans_lt ht.1
    have hd := ((hasDerivAt_id' t).add_const b).rpow_const
      (p := α) (Or.inl (add_pos_of_pos_of_nonneg ht' hb).ne')
    rw [one_mul] at hd
    exact hd.sub (hasDerivAt_rpow_const (Or.inl ht'.ne'))
  · intro t ht
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (hx.trans_lt ht.1) (le_add_of_nonneg_right hb)
        (sub_nonpos.mpr ha'.le)) ha.le)

theorem negative_increment_decay (ha : α ≤ 0) (hx : 0 < x) (hxy : x ≤ y)
    (hb : 0 ≤ b) : y^α - (y+b)^α ≤ x^α - (x+b)^α := by
  refine decreasing_of_slope (f := fun t => t^α - (t+b)^α)
    (f' := fun t => α*t^(α-1) - α*(t+b)^(α-1)) hxy ?_ ?_ ?_
  · have hc : ContinuousOn (fun t => t^α) (Icc x y) :=
      continuousOn_id.rpow_const (fun t ht => Or.inl (hx.trans_le ht.1).ne')
    refine hc.sub ?_
    exact (continuousOn_id.add continuousOn_const).rpow_const
      (fun t ht => Or.inl (add_pos_of_pos_of_nonneg (hx.trans_le ht.1) hb).ne')
  · intro t ht
    have hp := hx.trans ht.1
    have hd := ((hasDerivAt_id' t).add_const b).rpow_const
      (p := α) (Or.inl (add_pos_of_pos_of_nonneg hp hb).ne')
    rw [one_mul] at hd
    exact (hasDerivAt_rpow_const (Or.inl hp.ne')).sub hd
  · intro t ht
    exact sub_nonpos.mpr (mul_le_mul_of_nonpos_left
      (rpow_le_rpow_of_nonpos (hx.trans ht.1) (le_add_of_nonneg_right hb)
        (by linarith : α-1 ≤ 0)) ha)

theorem curvature_decay (ha : 0 < α) (ha' : α < 1) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hb : 0 ≤ b) :
    ((y+b)^α-y^α) - ((y+b+b)^α-(y+b)^α) ≤
      ((x+b)^α-x^α) - ((x+b+b)^α-(x+b)^α) := by
  let D := fun t : ℝ => α * t^(α-1)
  refine decreasing_of_slope (f := fun t => ((t+b)^α-t^α) - ((t+b+b)^α-(t+b)^α))
    (f' := fun t => (D (t+b)-D t) - (D (t+b+b)-D (t+b))) hxy ?_ ?_ ?_
  · have hc : ContinuousOn (fun t => t^α) (Icc x y) :=
      continuousOn_id.rpow_const (fun _ _ => Or.inr ha.le)
    have hc' : ContinuousOn (fun t => (t+b)^α) (Icc x y) :=
      (continuousOn_id.add continuousOn_const).rpow_const (fun _ _ => Or.inr ha.le)
    exact (hc'.sub hc).sub
      ((((continuousOn_id.add continuousOn_const).add continuousOn_const).rpow_const
        (fun _ _ => Or.inr ha.le)).sub hc')
  · intro t ht
    have hp := hx.trans_lt ht.1
    have hp' := add_pos_of_pos_of_nonneg hp hb
    have hd := ((hasDerivAt_id' t).add_const b).rpow_const (p := α) (Or.inl hp'.ne')
    have hd' := (((hasDerivAt_id' t).add_const b).add_const b).rpow_const
      (p := α) (Or.inl (add_pos_of_pos_of_nonneg hp' hb).ne')
    rw [one_mul] at hd hd'
    exact (hd.sub (hasDerivAt_rpow_const (Or.inl hp.ne'))).sub (hd'.sub hd)
  · intro t ht
    have hh := negative_increment_decay (sub_nonpos.mpr ha'.le) (hx.trans_lt ht.1)
      (le_add_of_nonneg_right hb) hb
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hh ha.le]

/-- Composition with the fractional time variable preserves the
three comparison inequalities. A second difference with unequal
steps splits into a short decrement and an equal-step difference. -/
theorem Shape.compose (h : Shape u (T^α)) (ha : 0 < α) (ha' : α < 1) :
    Shape (fun t => u (t^α)) T := by
  have hpow {a b : ℝ} (ha₀ : 0 ≤ a) (hab : a ≤ b) := rpow_le_rpow ha₀ hab ha.le
  constructor
  · intro x y hx hxy hy
    exact h.dec (rpow_nonneg hx _) (hpow hx hxy) (hpow (hx.trans hxy) hy)
  · intro x y b hx hxy hb hy
    have hgap := h.gap_mono (rpow_nonneg hx _) (hpow hx hxy)
      (sub_nonneg.mpr (hpow (hx.trans hxy) (le_add_of_nonneg_right hb)))
      (increment_decay ha ha' hx hxy hb)
      (by rw [add_sub_cancel]; exact hpow (add_nonneg hx hb) (by linarith))
      (by rw [add_sub_cancel]; exact hpow (add_nonneg (hx.trans hxy) hb) hy)
    simpa only [fall, add_sub_cancel] using hgap
  · intro x y b hx hxy hb hy
    let d := fun r : ℝ => (r+b+b)^α - (r+b)^α
    let e := fun r : ℝ => ((r+b)^α - r^α) - d r
    let c := fun r : ℝ => r^α + e r
    have hd (r : ℝ) (hr : 0 ≤ r) : 0 ≤ d r :=
      sub_nonneg.mpr (hpow (add_nonneg hr hb) (le_add_of_nonneg_right hb))
    have he (r : ℝ) (hr : 0 ≤ r) : 0 ≤ e r :=
      sub_nonneg.mpr (increment_decay ha ha' hr (le_add_of_nonneg_right hb) hb)
    have h₀ : 0 ≤ c x := add_nonneg (rpow_nonneg hx _) (he x hx)
    have hdy : d y ≤ d x :=
      increment_decay ha ha' (add_nonneg hx hb) (add_le_add_left hxy b) hb
    have hey : e y ≤ e x := curvature_decay ha ha' hx hxy hb
    have hcx : c x ≤ c y := by
      unfold c e
      linarith only [hdy, hpow (add_nonneg hx hb) (add_le_add_left hxy b)]
    have heq (r : ℝ) : c r + d r = (r+b)^α := by unfold c e; ring
    have hend (r : ℝ) (hr : 0 ≤ r) (hr' : r+b+b ≤ T) :
        c r+d r+d r ≤ T^α := by
      rw [heq]
      unfold d
      rw [add_sub_cancel]
      exact hpow (add_nonneg (add_nonneg hr hb) hb) hr'
    have y₀ := hx.trans hxy
    have hty := hend y y₀ hy
    have htx := hend x hx (by linarith)
    have hdx := hd x hx
    have hdy₀ := hd y y₀
    have H := h.gap_mono (rpow_nonneg hx _) (hpow hx hxy) (he y y₀) hey
      (show c x ≤ T^α by linarith) (show c y ≤ T^α by linarith)
    have H' := (h.curve h₀ hcx hdy₀ hty).trans (h.curve_length h₀ hdy₀ hdy htx)
    have split (r : ℝ) :
        bend (fun t => u (t^α)) r b = fall u (r^α) (e r) + bend u (c r) (d r) := by
      unfold bend fall
      rw [heq, show (r+b)^α + d r = (r+b+b)^α by unfold d; ring]
      unfold c
      ring
    rw [split, split]
    exact add_le_add H H'

theorem Mode.shape (h : Mode α q T u) (ha : 0 < α) (ha' : α < 1)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hT : 0 ≤ T) : Shape u T := by
  have H := (h.parameter_shape ha hT hq h₀ (show (1:ℝ) ∈ Icc 0 1 from
    ⟨zero_le_one,le_rfl⟩)).compose ha ha'
  have e (x : ℝ) (hx : 0 ≤ x) : path α u (x^α) 1 = u x := by
    rw [path, dilation, mul_one, rpow_rpow_inv hx ha.ne']
  constructor
  · intro x y hx hxy hy
    simpa only [e x hx, e y (hx.trans hxy)] using H.dec hx hxy hy
  · intro x y b hx hxy hb hy
    have hy₀ := hx.trans hxy
    simpa only [fall, e x hx, e y hy₀, e (x+b) (add_nonneg hx hb),
      e (y+b) (add_nonneg hy₀ hb)] using H.gap hx hxy hb hy
  · intro x y b hx hxy hb hy
    have hy₀ := hx.trans hxy
    simpa only [bend, fall, e x hx, e y hy₀, e (x+b) (add_nonneg hx hb),
      e (y+b) (add_nonneg hy₀ hb), e (x+b+b) (by linarith),
      e (y+b+b) (by linarith)] using H.curve hx hxy hb hy

#print axioms Mode.shape

end NonLocalLib.Application.H7Continue
