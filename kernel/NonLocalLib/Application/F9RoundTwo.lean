module

public import NonLocalLib.Application.F9
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Topology Set Metric NonLocalLib.Kernel.BoundaryHolder


noncomputable section

namespace NonLocalLib.Application.F9

variable {X : Type*} [MetricSpace X] {Ω : Set X} {s α G K D : ℝ}

/-- The gain in powers of the boundary distance cancels both denominators. -/
theorem boundaryWeightCancel {x y d r : ℝ} (hd : 0 < d) (hr : d ≤ r)
    (hx : r ≤ x) (hy : r ≤ y) (hs : 0 < s) (g h : ℝ) :
    d^(2*s) * |g / x^s - h / y^s| ≤ r^s * |g-h| + |h| * |y^s-x^s| := by
  have hr' : 0 < r := hd.trans_le hr
  have hx' : 0 < x := hr'.trans_le hx
  have hy' : 0 < y := hr'.trans_le hy
  have h1 : d^(2*s) ≤ r^s * x^s := by
    rw [two_mul,Real.rpow_add hd]
    exact mul_le_mul (Real.rpow_le_rpow hd.le hr hs.le)
      (Real.rpow_le_rpow hd.le (hr.trans hx) hs.le) (by positivity) (by positivity)
  have h2 : d^(2*s) ≤ x^s * y^s := by
    rw [two_mul,Real.rpow_add hd]
    exact mul_le_mul (Real.rpow_le_rpow hd.le (hr.trans hx) hs.le)
      (Real.rpow_le_rpow hd.le (hr.trans hy) hs.le) (by positivity) (by positivity)
  have he : g / x^s - h / y^s = (g-h) / x^s + h * (y^s-x^s)/(x^s*y^s) := by
    field_simp
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ d^(2*s))).trans
  rw [mul_add,abs_div,abs_div,abs_of_pos (by positivity : 0 < x^s),
    abs_of_pos (by positivity : 0 < x^s*y^s),abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by field_simp))
    ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by field_simp))

-- claim: F9-t1-5@1
/-- Theorem 1.5, pp. 27-28, first term after equation (4.2). From the
weighted source norm and its sup bound, derive both terms of the weighted
norm of g/δ^s on every inner domain, using only d ≤ δ. D bounds the
diameter. The commutator and Schauder estimates, the absorption argument
and exhaustion of the boundary strip are separate steps. -/
theorem weightedSource (ho : IsOpen Ω) (hne : (frontier Ω).Nonempty)
    (hs : s ∈ Ioc 0 1) (ha : 0 < α) (has : α ≤ s)
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D)
    (g : X → ℝ) (hG : 0 ≤ G) (hg : ∀ x ∈ Ω, |g x| ≤ G)
    (hsup : ∀ x ∈ Ω, radius Ω x^(s-α)*|g x| ≤ K)
    (hsemi : ∀ x ∈ Ω, ∀ y ∈ Ω,
      min (radius Ω x) (radius Ω y)^s * |g x-g y| ≤ K*dist x y^α)
    {U : Set X} (hU : U ⊆ Ω) (d : X → ℝ)
    (hd : ∀ x ∈ U, 0 < d x ∧ d x ≤ radius Ω x) :
    (∀ x ∈ U, d x^(2*s-α) * |quotient Ω s g x| ≤ K) ∧
    ∀ x ∈ U, ∀ y ∈ U,
      min (d x) (d y)^(2*s) * |quotient Ω s g x - quotient Ω s g y| ≤
        (K + G * D^(s-α)) * dist x y^α := by
  constructor
  · intro x hx
    have hp := radius_pos ho hne (hU hx)
    apply le_trans _ (hsup x (hU hx))
    apply (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hd x hx).1.le (hd x hx).2 (by linarith [hs.1] : 0 ≤ 2*s-α))
      (abs_nonneg _)).trans_eq
    rw [quotient,abs_div,abs_of_pos (by positivity : 0 < radius Ω x ^ s),
      show 2*s-α = s-α+s by ring,Real.rpow_add hp]
    field_simp
  · intro x hx y hy
    have h := boundaryWeightCancel (lt_min (hd x hx).1 (hd y hy).1)
      (min_le_min (hd x hx).2 (hd y hy).2) (min_le_left _ _) (min_le_right _ _) hs.1
      (g x) (g y)
    rw [abs_sub_comm (radius Ω y ^ s)] at h
    apply h.trans
    rw [add_mul,mul_assoc]
    apply add_le_add (hsemi x (hU hx) y (hU hy))
    apply mul_le_mul (hg y (hU hy)) _ (abs_nonneg _) hG
    apply (radius_power Ω hs x y).trans
    have he : dist x y ^ s = dist x y ^ (s-α) * dist x y ^ α := by
      by_cases hxy : x = y
      · simp [hxy,Real.zero_rpow hs.1.ne',Real.zero_rpow ha.ne']
      rw [← Real.rpow_add (dist_pos.mpr hxy),sub_add_cancel]
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow dist_nonneg (hD x (hU hx) y (hU hy)) (sub_nonneg.mpr has))
      (by positivity)

#print axioms weightedSource

end NonLocalLib.Application.F9
