module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Inverse-clock moment and renewal events

Meerschaert and Scheffler, J. Appl. Probab. 41 (2004), PDF
pp. 6–7, DOI 10.1239/jap/1091543414. These models refer to
the journal text at the indexed URL. Its bytes could not be
compared with the archived digest.
-/

public section
namespace NonLocalLib.Application.H3Moments
open Filter Topology Real Set

-- claim: H3-t3-1@1
/-- Model for the moment contradiction in (3.4)–(3.5). M is the
two-time moment, D its second-coordinate derivative. Fix the
middle time at 3 and differentiate with respect to the outer times.
The product-of-means identity for independent adjacent increments
then contradicts the mixed moment. The moment formulas and their
probabilistic interpretation are assumptions. -/
theorem moment_obstruction (M D : ℝ → ℝ → ℝ) {K β : ℝ} (C : ℝ)
    (hk : 0 < K) (hb : β < 1)
    (hy : ∀ x y, 0 < x → x < y → HasDerivAt (M x) (D x y) y)
    (hx : ∀ x y, 0 < x → x < y →
      HasDerivAt (fun z => D z y) (K * x^(β-1) * (y-x)^(β-1)) x) :
    ¬ (∀ x y : ℝ, 0 < x → x < 3 → 3 < y →
      M 3 y - M x y - M 3 3 + M x 3 =
        (C*y^β - C*(3:ℝ)^β) * (C*(3:ℝ)^β - C*x^β)) := by
  intro hind
  have der (y : ℝ) (h : 0 < y) :
      HasDerivAt (fun r : ℝ => C*r^β) (C * (β * y^(β-1))) y :=
    (Real.hasDerivAt_rpow_const (p := β) (Or.inl h.ne')).const_mul C
  have one (x : ℝ) (h : x ∈ Ioo (0:ℝ) 3) :
      D 3 4 - D x 4 =
        C * (β * (4:ℝ)^(β-1)) * (C*(3:ℝ)^β - C*x^β) := by
    have hl := (((hy 3 4 (by norm_num) (by norm_num)).sub
      (hy x 4 h.1 (by linarith [h.2]))).sub_const (M 3 3)).add_const (M x 3)
    have hr := ((der 4 (by norm_num)).sub_const (C*(3:ℝ)^β)).mul_const (C*(3:ℝ)^β-C*x^β)
    refine hl.unique (hr.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (show (3:ℝ) < 4 by norm_num)] with y hy'
    exact hind x y h.1 h.2 hy'
  have two (x : ℝ) (h : x ∈ Ioo (0:ℝ) 3) :
      K * (4-x)^(β-1) = C^2 * β^2 * (4:ℝ)^(β-1) := by
    have hl := (hx x 4 h.1 (by linarith [h.2])).const_sub (D 3 4)
    have hr := ((der x h.1).const_sub (C*(3:ℝ)^β)).const_mul (C * (β * (4:ℝ)^(β-1)))
    have he := hl.unique (hr.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds h.1 h.2] with z hz
      exact one z hz))
    apply (mul_right_cancel₀ (rpow_pos_of_pos h.1 (β-1)).ne')
    linarith
  have eq := (two 1 (by constructor <;> norm_num)).trans
    (two 2 (by constructor <;> norm_num)).symm
  have lt := rpow_lt_rpow_of_neg (show (0:ℝ) < 4-2 by norm_num)
    (show (4:ℝ)-2 < 4-1 by norm_num) (sub_neg.mpr hb)
  exact (mul_lt_mul_of_pos_left lt hk).ne eq

#print axioms moment_obstruction

-- claim: H3-t3-2@1
/-- For arbitrary finite observation sets, express every lower
orthant event by passage of the partial sums at ceiling indices.
Their scaled indices converge to the desired thresholds even at
zero. Weak convergence of the partial sums and the absence of atoms
at observation times are separate probabilistic steps. -/
theorem renewal_events {I Ω : Type*} [Fintype I] (T : Ω → ℕ → ℝ)
    (N : Ω → ℝ → ℕ) (t x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (count : ∀ ω r k, k ≤ N ω r ↔ T ω k ≤ r)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop) :
    (∀ n, {ω | ∀ i, (N ω (t i):ℝ)/b n < x i} =
      {ω | ∀ i, t i < T ω ⌈b n*x i⌉₊}) ∧
    ∀ i, Tendsto (fun n => (⌈b n*x i⌉₊:ℝ)/b n) atTop (𝓝 (x i)) := by
  constructor
  · intro n
    ext ω
    simp only [mem_ofPred_eq]
    apply forall_congr'
    intro i
    rw [div_lt_iff₀ (hb n), mul_comm (x i), ← not_le, ← Nat.ceil_le, count, not_le]
  · intro i
    have hlim := (tendsto_inv_atTop_zero.comp ht).const_add (x i)
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
    · intro n
      rw [le_div_iff₀ (hb n), mul_comm]
      exact Nat.le_ceil _
    · intro n
      change (⌈b n*x i⌉₊:ℝ)/b n ≤ x i + (b n)⁻¹
      rw [div_le_iff₀ (hb n), add_mul, inv_mul_cancel₀ (hb n).ne', mul_comm (x i)]
      exact (Nat.ceil_lt_add_one (mul_nonneg (hb n).le (hx i))).le

#print axioms renewal_events

end NonLocalLib.Application.H3Moments
