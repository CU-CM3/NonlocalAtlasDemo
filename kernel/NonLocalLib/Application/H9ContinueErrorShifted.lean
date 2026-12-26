module

public import NonLocalLib.Application.H9ContinueErrorMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Shifted Taylor impulses from the compatible remainder

If a source time is (j−ξ)τ, with 0 ≤ ξ ≤ 1, the succeeding grid
samples of its truncated monomial are proportional to (n+ξ)^(k−1).
The following generating moment and its consistency estimate are
uniform in the fractional offset ξ. Setting ξ = 0 recovers the
last initial Taylor mode in (9).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

def shiftedMoment (k : ℕ) (ξ : ℝ) (w : ℂ) :=
  ∑ i ∈ range k, ((ξ:ℂ)^i / (i.factorial:ℂ)) *
    (moment (k-1-i) w / ((k-1-i).factorial:ℂ))

def shiftedRegular (k : ℕ) (ξ : ℝ) (z : ℂ) :=
  ∑ i ∈ range k, ((ξ:ℂ)^i / (i.factorial:ℂ)) *
    (regularMoment (k-1-i) z / ((k-1-i).factorial:ℂ))

theorem shifted_zero (hk : 1 ≤ k) (w : ℂ) :
    shiftedMoment k 0 w = moment (k-1) w / ((k-1).factorial:ℂ) := by
  unfold shiftedMoment
  rw [Finset.sum_eq_single_of_mem 0 (mem_range.mpr hk)]
  · simp
  · intro i _ hi
    simp [zero_pow hi]

theorem shifted_expansion (k : ℕ) (ξ : ℝ) (hz : z ≠ 0) (h : exp (-z) ≠ 1) :
    z^k * shiftedMoment k ξ (exp (-z)) =
      (∑ i ∈ range k, ((ξ:ℂ)*z)^i / (i.factorial:ℂ)) + z^k * shiftedRegular k ξ z := by
  unfold shiftedMoment shiftedRegular
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hx : (z^k * (z⁻¹)^(k-1-i+1)) = z^i := by
    have he : z^k = z^i * z^(k-1-i+1) := by rw [← pow_add,show i+(k-1-i+1)=k by omega]
    rw [he,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hz),mul_one]
  have hfac : ((k-1-i).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [moment_expansion _ hz h,add_div,mul_div_cancel_left₀ _ hfac,mul_add,mul_add,mul_pow]
  congr 1
  rw [mul_left_comm, hx]
  ring

theorem factorial_ratio (j : ℕ) (z : ℂ) : ‖z / (j.factorial:ℂ)‖ ≤ ‖z‖ := by
  rw [norm_div,Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos j)

theorem regular_bound (a : Stable k α cfl β θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r φ ξ : ℝ, (r,φ) ∈ region θ → ξ ∈ Icc (0:ℝ) 1 →
      ‖shiftedRegular k ξ (point r φ)‖ ≤ B := by
  choose C hC hc using regularMoment_bound a
  refine ⟨∑ i ∈ range k, C (k-1-i),Finset.sum_nonneg (fun i _ => (hC _).le),
    fun r φ ξ hp hξ => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [Complex.norm_mul]
  have h₁ : ‖(ξ:ℂ)^i‖ ≤ 1 := by
    rw [norm_pow,Complex.norm_of_nonneg hξ.1]
    exact pow_le_one₀ hξ.1 hξ.2
  exact (mul_le_of_le_one_left (norm_nonneg _) ((factorial_ratio _ _).trans h₁)).trans
    ((factorial_ratio _ _).trans (hc _ _ _ hp))

theorem shifted_order (a : Stable k α cfl β θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r φ ξ : ℝ, 0 < r → (r,φ) ∈ region θ → ξ ∈ Icc (0:ℝ) 1 →
      ‖(r:ℂ)^k * shiftedMoment k ξ (exp (-point r φ)) -
        ((direction φ)⁻¹)^k * exp ((ξ:ℂ)*point r φ)‖ ≤ C * r^k := by
  obtain ⟨B,hB,h⟩ := regular_bound a
  refine ⟨B+Real.exp (cutoffRadius 1 θ),by positivity,fun r φ ξ hr hp hξ => ?_⟩
  have hz := norm_ne_zero_iff.mp ((point_norm hr.le φ).trans_ne hr.ne')
  have hv := norm_ne_zero_iff.mp ((direction_unit φ).trans_ne one_ne_zero)
  have hnorm : ‖direction φ ^ k‖ = 1 := by rw [norm_pow,direction_unit,one_pow]
  have hx : ‖(ξ:ℂ)*point r φ‖ ≤ r := by
    rw [Complex.norm_mul,Complex.norm_of_nonneg hξ.1,point_norm hr.le]
    exact mul_le_of_le_one_left hr.le hξ.2
  have hz' := hx.trans (a.bounds hp).2.1
  have emul (w : ℂ) : ‖w‖ = ‖direction φ ^ k * w‖ := by rw [Complex.norm_mul,hnorm,one_mul]
  rw [emul (_ - _),mul_sub,← mul_assoc,← mul_assoc,
    inv_pow,mul_inv_cancel₀ (pow_ne_zero k hv),one_mul,
    mul_comm (direction φ ^ k) ((r:ℂ)^k),← mul_pow,← point,
    shifted_expansion _ _ hz (a.image_ne hp hr),add_sub_right_comm,add_comm _ (_ * shiftedRegular _ _ _),
    add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_mul,norm_pow,point_norm hr.le,mul_comm B]
    exact mul_le_mul_of_nonneg_left (h _ _ _ hp hξ) (pow_nonneg hr.le k)
  · rw [norm_sub_rev,mul_comm _ (r^k)]
    exact (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) (Real.exp_le_exp.mpr hz')
        (Real.exp_pos _).le (pow_nonneg hr.le _))

#print axioms shifted_order

end NonLocalLib.Application.H9Continue
