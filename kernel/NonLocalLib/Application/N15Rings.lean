module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N15 · ring grading and the horizontal scale of Table 3

Index the rings from the exterior toward the center. Their positive
widths are differences of consecutive powers of j/M. We estimate
the sum of reciprocal widths used to count mesh points in Section 5.2.
-/

@[expose] public section
noncomputable section
open Finset
namespace NonLocalLib.Application.N15.Rings

def endpoint (M : ℕ) (p : ℝ) (j : ℕ) := ((j:ℝ)/M)^p
def width (M : ℕ) (p : ℝ) (j : ℕ) := endpoint M p (j+1) - endpoint M p j

variable {p a b : ℝ} {M : ℕ}

theorem step_bounds (ha : 0 ≤ a) (hb : a < b) (hp : 1 ≤ p) (hp' : p < 2) :
    0 < b^p - a^p ∧
    (2-p)*(b-a)^2 ≤ (b^p-a^p)*(b^(2-p)-a^(2-p)) := by
  have h : 0 < b := ha.trans_lt hb
  have z : 0 ≤ a/b := div_nonneg ha h.le
  have l : a/b < 1 := (div_lt_one h).mpr hb
  have q : 0 < 2-p := by linarith
  have u : (a/b)^p ≤ a/b := by
    rcases z.eq_or_lt with e|e
    · rw [←e,Real.zero_rpow (show p ≠ 0 by linarith)]
    simpa using Real.rpow_le_rpow_of_exponent_ge e l.le hp
  have v := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ a/b-1 by linarith) q.le (show 2-p ≤ 1 by linarith)
  rw [show 1 + (a/b - 1) = a/b by ring] at v
  have e₁ : b^p-a^p = b^p*(1-(a/b)^p) := by
    rw [Real.div_rpow ha h.le]
    field_simp

  have e₂ : b^(2-p)-a^(2-p) = b^(2-p)*(1-(a/b)^(2-p)) := by
    rw [Real.div_rpow ha h.le]
    field_simp

  have hpw : b^p * b^(2-p) = b^2 := by
    rw [← Real.rpow_add h,show p+(2-p)=2 by ring,Real.rpow_two]
  rw [e₁,e₂]
  have one : 0 < 1-(a/b)^p := by linarith
  refine ⟨mul_pos (by positivity) one,?_⟩
  have m := mul_le_mul (show 1-a/b ≤ 1-(a/b)^p by linarith)
      (show (2-p)*(1-a/b) ≤ 1-(a/b)^(2-p) by linarith)
      (mul_nonneg q.le (sub_nonneg.mpr l.le)) one.le
  rw [mul_mul_mul_comm, hpw]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left m (sq_nonneg b))
  field_simp


theorem widths_sum (hM : 0 < M) (hp : 0 < p) :
    ∑ j ∈ range M, width M p j = 1 := by
  unfold width
  rw [sum_range_sub]
  have h : (M:ℝ) ≠ 0 := by positivity
  simp [endpoint,h,Real.zero_rpow hp.ne']

theorem width_pair (hM : 0 < M) (hp : 1 ≤ p) (hp' : p < 2) (j : ℕ) :
    0 < width M p j ∧
    (2-p)*(width M p j)⁻¹ ≤ (M:ℝ)^2*width M (2-p) j := by
  have h : (0:ℝ) < M := by positivity
  have e := step_bounds (show 0 ≤ (j:ℝ)/M by positivity)
    (show (j:ℝ)/M < ((j+1:ℕ):ℝ)/M by
      exact div_lt_div_of_pos_right (by simp) h) hp hp'
  have b := e.2
  rw [show ((j+1:ℕ):ℝ)/M - (j:ℝ)/M = (M:ℝ)⁻¹ by
    push_cast; field_simp; ring, inv_pow] at b
  have pos : 0 < width M p j := e.1
  refine ⟨pos,?_⟩
  rw [←div_eq_mul_inv, div_le_iff₀ pos]
  rw [←div_eq_mul_inv, div_le_iff₀ (by positivity)] at b
  unfold width endpoint
  linarith only [b]

-- claim: N15-result-6@1
/-- For the mesh of Section 5.2 with 1 ≤ μ < 2 the reciprocal-width
sum lies between M² and M²/(2−μ). This justifies the order of the
node proxy used for the horizontal scale. It does not reproduce
the energy slopes in Tables 1 and 3 or construct a triangulation. -/
theorem ring_count (hM : 0 < M) (hp : 1 ≤ p) (hp' : p < 2) :
    let N := ∑ j ∈ range M, (width M p j)⁻¹
    (M:ℝ)^2 ≤ N ∧ N ≤ (M:ℝ)^2 / (2-p) := by
  dsimp only
  constructor
  · have aux (j : ℕ) :
        2*(M:ℝ) - (M:ℝ)^2*width M p j ≤ (width M p j)⁻¹ := by
      have h := (width_pair hM hp hp' j).1
      rw [← one_div,le_div_iff₀ h]
      nlinarith only [sq_nonneg (1-(M:ℝ)*width M p j)]
    have a := sum_le_sum (s := range M) (fun j _ => aux j)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum,
      widths_sum hM (by linarith)] at a
    linarith only [a]
  · have a := sum_le_sum (s := range M) (fun j _ => (width_pair hM hp hp' j).2)
    rw [←mul_sum,←mul_sum,widths_sum hM (by linarith),mul_one] at a
    rw [le_div_iff₀ (by linarith),mul_comm]
    exact a

#print axioms ring_count
end NonLocalLib.Application.N15.Rings
