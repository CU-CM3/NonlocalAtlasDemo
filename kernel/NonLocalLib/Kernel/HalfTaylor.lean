module

public import NonLocalLib.Kernel.HalfRow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided and centered bounds from a classical Neumann solution

The estimates use three successive scalar mean value bounds. A
Lipschitz derivative of the load suffices. Derivatives at the endpoints
refer to the supplied extensions to the real line.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.HalfRow
open Set

/-- A uniform bound on a derivative over a segment starting at zero. -/
theorem first {s B : ℝ} {F G : ℝ → ℝ} (hs : 0 ≤ s)
    (d : ∀ t ∈ Icc 0 s, HasDerivAt F (G t) t)
    (b : ∀ t ∈ Icc 0 s, |G t| ≤ B) :
    |F s - F 0| ≤ B*s := by
  rcases hs.eq_or_lt with rfl | h
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G h
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  rw [sub_zero, eq_div_iff h.ne'] at he
  rw [← he,abs_mul,abs_of_pos h]
  exact mul_le_mul_of_nonneg_right (b _ (Ioo_subset_Icc_self ht)) h.le

/-- The three initial coefficients vanish before applying this bound. -/
theorem cubic {s B : ℝ} (F G H J : ℝ → ℝ) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (f0 : F 0 = 0) (g0 : G 0 = 0) (h0 : H 0 = 0)
    (df : ∀ t ∈ Icc 0 s, HasDerivAt F (G t) t)
    (dg : ∀ t ∈ Icc 0 s, HasDerivAt G (H t) t)
    (dh : ∀ t ∈ Icc 0 s, HasDerivAt H (J t) t)
    (b : ∀ t ∈ Icc 0 s, |J t| ≤ B) : |F s| ≤ B*s^3 := by
  have bh (t : ℝ) (ht : t ∈ Icc 0 s) : |H t| ≤ B*s := by
    have sub : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc le_rfl ht.2
    have h := first ht.1 (fun y hy => dh y (sub hy)) (fun y hy => b y (sub hy))
    rw [h0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 hb)
  have bg (t : ℝ) (ht : t ∈ Icc 0 s) : |G t| ≤ B*s*s := by
    have sub : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc le_rfl ht.2
    have h := first ht.1 (fun y hy => dg y (sub hy)) (fun y hy => bh y (sub hy))
    rw [g0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have h := first hs df bg
  rw [f0, sub_zero] at h
  exact h.trans_eq (by ring)

/-- Classical equation −u''=f on the extended interval. The bound on
f' and its Lipschitz constant use the same nonnegative constant A. -/
structure ClassicalData (A : ℝ) (u v f g : ℝ → ℝ) : Prop where
  du : ∀ x ∈ Icc (0:ℝ) 2, HasDerivAt u (v x) x
  dv : ∀ x ∈ Icc (0:ℝ) 2, HasDerivAt v (-f x) x
  df : ∀ x ∈ Icc (0:ℝ) 2, HasDerivAt f (g x) x
  neumann : v 0 = 0
  bounded : ∀ x ∈ Icc (0:ℝ) 2, |g x| ≤ A
  modulus : ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2, |g x-g y| ≤ A*|x-y|

variable {u v f g : ℝ → ℝ} {A δ x s : ℝ}

theorem ClassicalData.at_zero (r : ClassicalData A u v f g) (hA : 0 ≤ A) (hs : s ∈ Icc 0 2) :
    |remainder u (f 0) s| ≤ A*s^3 := by
  have sub : Icc 0 s ⊆ Icc 0 2 := Icc_subset_Icc le_rfl hs.2
  refine cubic (remainder u (f 0)) (fun t => v t + f 0*t) (fun t => f 0-f t) (fun t => -g t)
    hs.1 hA (by simp [remainder]) (by simp [r.neumann]) (by simp) ?_ ?_ ?_ ?_
  · intro t ht
    convert ((r.du t (sub ht)).sub_const (u 0)).fun_add
      ((((hasDerivAt_id' t).pow 2).const_mul (f 0)).div_const 2) using 1
    · funext y
      simp [remainder, div_eq_mul_inv]
    · norm_num
      ring
  · intro t ht
    convert (r.dv t (sub ht)).fun_add ((hasDerivAt_id' t).const_mul (f 0)) using 1
    ring
  · exact fun t ht => (r.df t (sub ht)).const_sub (f 0)
  · exact fun t ht => by rw [abs_neg]; exact r.bounded _ (sub ht)

theorem ClassicalData.centered (r : ClassicalData A u v f g) (hA : 0 ≤ A)
    (hx : x ∈ Ico 0 1) (hs : 0 ≤ s) (le : s ≤ x) :
    |2*u x-u (x+s)-u (x-s)-s^2*f x| ≤ 2*A*s^4 := by
  have ax := hx.2
  have bx := hx.1
  have plus (t : ℝ) (ht : t ∈ Icc 0 s) : x+t ∈ Icc (0 : ℝ) 2 :=
    ⟨add_nonneg bx ht.1,by linarith [ht.2]⟩
  have minus (t : ℝ) (ht : t ∈ Icc 0 s) : x-t ∈ Icc (0 : ℝ) 2 :=
    ⟨sub_nonneg.mpr (ht.2.trans le),by linarith [ht.1]⟩
  have dpos (t : ℝ) : HasDerivAt (fun a => x+a) 1 t := (hasDerivAt_id' t).const_add _
  have dneg (t : ℝ) : HasDerivAt (fun a => x-a) (-1) t := (hasDerivAt_id' t).const_sub _
  rw [show 2*A*s^4 = (2*A*s)*s^3 by ring]
  refine cubic (fun t => 2*u x-u (x+t)-u (x-t)-t^2*f x)
    (fun t => -v (x+t)+v (x-t)-2*t*f x)
    (fun t => f (x+t)+f (x-t)-2*f x)
    (fun t => g (x+t)-g (x-t)) hs (by positivity)
    (by simp; ring) (by simp) (by simp; ring) ?_ ?_ ?_ ?_
  · intro t ht
    have p := HasDerivAt.comp t (h := fun y => x+y) (r.du _ (plus t ht)) (dpos t)
    have n := HasDerivAt.comp t (h := fun y => x-y) (r.du _ (minus t ht)) (dneg t)
    convert ((p.const_sub (2*u x)).fun_sub n).fun_sub
      (((hasDerivAt_id' t).pow 2).mul_const (f x)) using 1
    · rfl
    · norm_num
  · intro t ht
    have p := HasDerivAt.comp t (h := fun y => x+y) (r.dv _ (plus t ht)) (dpos t)
    have n := HasDerivAt.comp t (h := fun y => x-y) (r.dv _ (minus t ht)) (dneg t)
    convert (p.fun_neg.fun_add n).fun_sub
      (((hasDerivAt_id' t).const_mul 2).mul_const (f x)) using 1
    · rfl
    · norm_num
  · intro t ht
    have p := HasDerivAt.comp t (h := fun y => x+y) (r.df _ (plus t ht)) (dpos t)
    have n := HasDerivAt.comp t (h := fun y => x-y) (r.df _ (minus t ht)) (dneg t)
    convert (p.fun_add n).sub_const (2*f x) using 1
    · rfl
    · norm_num
      ring
  · intro t ht
    have m := r.modulus _ (plus t ht) _ (minus t ht)
    rw [show x+t-(x-t) = 2*t by ring,abs_of_nonneg (mul_nonneg (by norm_num) ht.1)] at m
    linarith only [m,mul_le_mul_of_nonneg_left ht.2 hA]

theorem ClassicalData.regular (r : ClassicalData A u v f g) (hA : 0 ≤ A)
    (small : δ ≤ 1) : Regular δ (2*A) u f where
  neumann := by
    intro z hz
    exact (r.at_zero hA ⟨hz.1,by linarith [hz.2]⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hz.1 _))
  load := by
    intro z hz
    have sub : Icc 0 z ⊆ Icc 0 2 := Icc_subset_Icc le_rfl (by linarith [hz.2])
    exact (first hz.1 (fun t ht => r.df t (sub ht)) (fun t ht => r.bounded t (sub ht))).trans
      (mul_le_mul_of_nonneg_right (by linarith) hz.1)
  centered := fun _ hx _ hs h => r.centered hA hx hs.1 h

end NonLocalLib.Kernel.HalfRow
