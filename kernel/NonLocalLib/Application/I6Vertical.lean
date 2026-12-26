module

public import NonLocalLib.Kernel.ExtensionFlux
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness for the vertical spectral equation

The difference of two decaying profiles with equal trace is zero.
No regularity at the singular endpoint, integrability of a second
derivative at zero, or prescribed boundary flux is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6

open Filter Set Topology NonLocalLib.Kernel.Extension

variable {m s a : ℝ} {f g : ℝ → ℝ}

structure Vertical (s m a : ℝ) (f : ℝ → ℝ) : Prop where
  bottom : Tendsto f (𝓝[>] 0) (𝓝 a)
  top : Tendsto f atTop (𝓝 0)
  diff : ∀ t > 0, DifferentiableAt ℝ f t
  equation : ∀ t > 0, HasDerivAt (fun y : ℝ => y ^ (1 - 2*s) * deriv f y)
    (m * t ^ (1 - 2*s) * f t) t

theorem Vertical.sub (u : Vertical s m a f) (v : Vertical s m a g) :
    Vertical s m 0 (fun t => f t - g t) where
  bottom := by simpa only [sub_self] using u.bottom.sub v.bottom
  top := by simpa only [sub_self] using u.top.sub v.top
  diff := fun t ht => (u.diff t ht).sub (v.diff t ht)
  equation := by
    intro t ht
    rw [mul_sub]
    apply ((u.equation t ht).sub (v.equation t ht)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    simp only [Pi.sub_apply, deriv_fun_sub (u.diff y hy) (v.diff y hy), mul_sub]

/-- The derivative of the weighted product f f' is nonnegative.
A positive interior square would require slopes of opposite signs in
the opposite order, contradicting monotonicity. -/
theorem Vertical.zero (u : Vertical s m 0 f) (hm : 0 < m) (x : ℝ) (hx : 0 < x) :
    f x = 0 := by
  let q := fun t => f t ^ 2
  let v := fun t => 2 * f t * deriv f t
  let p := fun t : ℝ => t ^ (1 - 2*s) * deriv f t * f t
  have dq (t : ℝ) (ht : 0 < t) : HasDerivAt q (v t) t := by
    simpa only [q, v, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (u.diff t ht).hasDerivAt.fun_pow 2
  have dp (t : ℝ) (ht : 0 < t) : HasDerivAt p
      (m * t ^ (1 - 2*s) * f t * f t + (t ^ (1 - 2*s) * deriv f t) * deriv f t) t :=
    (u.equation t ht).mul (u.diff t ht).hasDerivAt
  have mono : MonotoneOn p (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun t ht => (dp t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dp t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have tpos : 0 < t := interior_subset ht
      rw [(dp t tpos).deriv, mul_assoc _ (f t) (f t), mul_assoc _ (deriv f t) (deriv f t)]
      exact add_nonneg
        (mul_nonneg (by positivity) (mul_self_nonneg _))
        (mul_nonneg (by positivity) (mul_self_nonneg _))
  have slope {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      ∃ c ∈ Ioo a b, v c = (q b - q a) / (b - a) := by
    apply exists_hasDerivAt_eq_slope q v hab
    · exact fun t ht => (dq t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
    · exact fun t ht => dq t (ha.trans ht.1)
  by_contra h
  have hq : 0 < q x := sq_pos_of_ne_zero h
  have low : Tendsto q (𝓝[>] 0) (𝓝 0) := by simpa using u.bottom.pow 2
  have high : Tendsto q atTop (𝓝 0) := by simpa using u.top.pow 2
  obtain ⟨a, ha, hax⟩ := ((low.eventually (gt_mem_nhds hq)).and (Ioo_mem_nhdsGT hx)).exists
  obtain ⟨b, hb, hxb⟩ := ((high.eventually (gt_mem_nhds hq)).and (eventually_gt_atTop x)).exists
  obtain ⟨c, hc, dc⟩ := slope hax.1 hax.2
  obtain ⟨d, hd, dd⟩ := slope hx hxb
  have cp := hax.1.trans hc.1
  have dp' := hx.trans hd.1
  have plus : 0 < v c := dc.symm ▸ div_pos (sub_pos.mpr ha) (sub_pos.mpr hax.2)
  have minus : v d < 0 := dd.symm ▸ div_neg_of_neg_of_pos (sub_neg.mpr hb) (sub_pos.mpr hxb)
  have eq (t : ℝ) : p t = t ^ (1 - 2*s) * v t / 2 := by unfold p v; ring
  have cmp := mono (show c ∈ Ioi 0 from cp) (show d ∈ Ioi 0 from dp') (hc.2.trans hd.1).le
  rw [eq c, eq d] at cmp
  have l : 0 < c ^ (1 - 2*s) * v c / 2 := by positivity
  exact (l.trans_le cmp).not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) minus.le) (by norm_num))

theorem Vertical.unique (u : Vertical s m a f) (v : Vertical s m a g) (hm : 0 < m)
    (x : ℝ) (hx : 0 < x) : f x = g x :=
  sub_eq_zero.mp ((u.sub v).zero hm x hx)

theorem canonical (hs : s ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (a : ℝ) :
    Vertical s m a (fun t => a * mode s m t) where
  bottom := by simpa using (mode_zero hs.1 hm).const_mul a
  top := by simpa using (mode_at_top hs.1 hm).const_mul a
  diff := fun _ hy => (mode_deriv hs hm hy).differentiableAt.const_mul a
  equation := by
    intro t ht
    rw [show m * t ^ (1 - 2*s) * (a * mode s m t) =
      a * (m * t ^ (1 - 2*s) * mode s m t) by ring]
    apply ((harmonic hs hm ht).const_mul a).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [deriv_const_mul a (mode_deriv hs hm hy).differentiableAt]
    ring

end NonLocalLib.Application.I6
