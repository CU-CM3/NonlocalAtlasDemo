module

public import NonLocalLib.Application.N12Areas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N12 · comparison for all four powers in Figure 4

Use the normalized disk and the triangle plus sector areas from
Appendix A. The missing area of the central cell yields a necessary
polynomial equality for simultaneous matching of the two weights.
For exponent one, an additional lower bound on the axial area rules
out the small ratios left open by that equality.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Areas
open Real Weights

variable {r : ℝ}

theorem range (hr : 1/√2 < r) : 0.707 < r ∧ 1/2 < r^2 := by
  have h2 : (0:ℝ) < √2 := by positivity
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · refine lt_trans ?_ hr
    rw [lt_div_iff₀ h2]
    nlinarith [show 0 ≤ (0.707:ℝ) * √2 by positivity]
  · have z := pow_lt_pow_left₀ hr (by positivity) (show 2 ≠ 0 by decide)
    rwa [div_pow,e,one_pow] at z

def matchesBoth (r α : ℝ) :=
  axisArea r = axial α r 1 ∧ cornerArea r = diagonal α r 1

theorem needed {α : ℝ} (hr : 1/√2 < r) (hm : matchesBoth r α) :
    π * r^2 - 1 = volume α r * (2 + (√2:ℝ)^α) / 4 := by
  have eq := partition (show 1/2 ≤ r by linarith [(range hr).1])
  rw [hm.1,hm.2] at eq
  unfold axial diagonal influence at eq
  rw [Real.one_rpow,mul_one] at eq
  field_simp at eq
  linarith

theorem no_constant (hr : 1/√2 < r) (h : r ≤ 3/2) :
    ¬ matchesBoth r 0 := by
  intro he
  have e := needed hr he
  norm_num [volume] at e
  obtain ⟨hr₀,h₂⟩ := range hr
  have h₃ : r^2 ≤ 9/4 := by nlinarith
  have lb : 11/4 ≤ 8*r^2 - 3*r^4 := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr h₃),h₃]
  have b := mul_le_mul_of_nonneg_left lb pi_pos.le
  linarith only [b,e,pi_gt_three]

theorem small_axis (hr : 1/√2 < r) (h : r ≤ 3/4) :
    axial 1 r 1 < axisArea r := by
  obtain ⟨hr₀,h₂⟩ := range hr
  have hp : 0 < r := by linarith
  have ha : axial 1 r 1 = π*r^3/12 := by
    norm_num [axial,influence,volume]
    ring
  have z : 0 ≤ 1/(2*r) := by positivity
  have z' : 1/(2*r) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have v := Real.sin_le (arcsin_nonneg.mpr z)
  rw [sin_arcsin (by linarith) z'] at v
  have lo := mul_le_mul_of_nonneg_left v (sq_nonneg r)
  rw [show r^2 * (1/(2*r)) = r/2 by field_simp] at lo
  have w := Real.sq_sqrt (show 0 ≤ (2*r)^2 - 1 by linarith)
  have ha₀ := Real.sqrt_nonneg ((2*r)^2-1)
  rw [ha]
  unfold axisArea gap
  rcases le_total r 0.72 with hu|hu
  · have l : 1 ≤ √((2*r)^2-1) := by nlinarith
    have b := mul_le_mul pi_lt_d2.le (pow_le_pow_left₀ hp.le hu 3)
      (by positivity) (by norm_num)
    linarith only [b,lo,l,hr₀]
  · have l : 1.035 ≤ √((2*r)^2-1) := by nlinarith
    have b := mul_le_mul pi_lt_d2.le (pow_le_pow_left₀ hp.le h 3)
      (by positivity) (by norm_num)
    linarith only [b,lo,l,hu]

theorem no_inverse (hr : 1/√2 < r) (h : r ≤ 3/2) :
    ¬ matchesBoth r 1 := by
  intro he
  rcases le_total r (3/4) with hlo|hlo
  · exact (small_axis hr hlo).ne he.1.symm
  have e := needed hr he
  norm_num [volume] at e
  have hs : √(2:ℝ) < 1.415 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hp : 0 < r := by linarith
  have chord : 1.93 ≤ 6*r^2 - 3.415*r^3 := by
    have convex := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlo)
      (sub_nonneg.mpr h)) (show 0 ≤ 3.415*(r+2.25)-6 by linarith)
    linarith only [convex,hlo]
  have lb : 1.93 ≤ 6*r^2 - (2 + √2)*r^3 := by
    linarith only [chord,mul_le_mul_of_nonneg_right hs.le (by positivity : 0 ≤ r^3)]
  linarith only [e,mul_le_mul_of_nonneg_left lb pi_pos.le,pi_gt_d2]

theorem no_cube (hr : 1/√2 < r) (h : r ≤ 3/2) :
    ¬ matchesBoth r 3 := by
  intro he
  have e := needed hr he
  norm_num [volume] at e
  have s : √(2:ℝ)^3 = 2 * √2 := by
    rw [pow_succ,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hp : 0 < r := by linarith [(range hr).1]
  have hz : 1 ≤ √(2:ℝ) := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have lb : r^2 ≤ r*(2+√2^3)/2 := by rw [s]; nlinarith
  linarith only [e,mul_le_mul_of_nonneg_left lb pi_pos.le]

-- claim: N12-result-5@1
/-- For the intersection areas from Appendix A with h = 1,
the pair cannot equal both moment weights (56)–(58) for any
ratio in the interval of Figure 4, at any of its four powers.
This is an analytical comparison of the weights. It does not
rerun the plotted numerical experiment. -/
theorem no_joint_match (hr : 1/√2 < r) (h : r ≤ 3/2) :
    ¬matchesBoth r 0 ∧ ¬matchesBoth r 1 ∧ ¬matchesBoth r 2 ∧ ¬matchesBoth r 3 :=
  ⟨no_constant hr h, no_inverse hr h, mismatch hr h, no_cube hr h⟩

#print axioms no_joint_match
end NonLocalLib.Application.N12.Areas
