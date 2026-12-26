module

public import NonLocalLib.Application.N14PairedDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · The tail weights including the outer half of the first panel

Huang–Oberman §2.3 and §3.1. Distances below are measured in mesh units.
The tail starts one mesh spacing away from the singularity. At the first
node only the outward half of its basis contributes.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open Real Set MeasureTheory

/-- The linear tent and the even-node quadratic on their half supports. -/
def tent (q : Bool) (t : ℝ) := if q then 1 - t^2 else 1-t

theorem tent_nonneg (q : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ tent q t := by
  rcases ht with ⟨ht, ht'⟩
  cases q
  · exact sub_nonneg.mpr ht'
  · exact sub_nonneg.mpr (show t^2 ≤ 1 by nlinarith)

theorem tent_cont (q : Bool) : Continuous (tent q) := by
  unfold tent
  cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem tent_mass (q : Bool) :
    (∫ t in (0:ℝ)..1, tent q t) = if q then 2/3 else 1/2 := by
  have ht := (tent_cont q).intervalIntegrable (μ := volume) 0 1
  cases q
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t-t^2/2) _ ht]
    · norm_num
    intro t _
    have d := hasDerivAt_id' t
    convert d.sub ((d.pow 2).div_const 2) using 1
    simp [tent]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t-t^3/3) _ ht]
    · norm_num
    intro t _
    have d := hasDerivAt_id' t
    convert d.sub ((d.pow 3).div_const 3) using 1
    simp [tent]

def halfFirst (p t : ℝ) := (1/(1+t))^p

theorem half_cont {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (p : ℝ) :
    ContinuousOn (halfFirst p) (uIcc a b) := by
  rw [uIcc_of_le hab]
  intro t ht
  have : 0 < 1+t := by linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  unfold halfFirst
  fun_prop (disch := first | (left; positivity) | positivity)

theorem first_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (p : ℝ) :
    IntervalIntegrable (fun t => oddBasis t * halfFirst p t) volume a b :=
  (odd_cont.continuousOn.mul (half_cont ha hab p)).intervalIntegrable

theorem first_quad {p : ℝ} (hp : 0 ≤ p) :
    0 < ∫ t in (0:ℝ)..2, oddBasis t * halfFirst p t := by
  have h₁ := first_int le_rfl zero_le_one p
  have h₂ := first_int zero_le_one (by norm_num : (1:ℝ) ≤ 2) p
  have hfront : (∫ t in (0:ℝ)..1, oddBasis t) * halfFirst p 1 ≤
      ∫ t in (0:ℝ)..1, oddBasis t * halfFirst p t := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on zero_le_one
      ((odd_cont.intervalIntegrable _ _).mul_const _) h₁
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (odd_left ht)
    exact Real.rpow_le_rpow (by norm_num)
      (one_div_le_one_div_of_le (by linarith [ht.1]) (by linarith [ht.2])) hp
  have hback : (∫ t in (1:ℝ)..2, oddBasis t) * halfFirst p 1 ≤
      ∫ t in (1:ℝ)..2, oddBasis t * halfFirst p t := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((odd_cont.intervalIntegrable _ _).mul_const _) h₂
    intro t ht
    apply mul_le_mul_of_nonpos_left _ (odd_right ht)
    have h : 0 < 1+t := by linarith [ht.1]
    exact Real.rpow_le_rpow (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (by linarith [ht.1])) hp
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  apply lt_of_lt_of_le _ (add_le_add hfront hback)
  rw [odd_front, odd_back, ← add_mul]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Tail contribution at unit spacing before adding the singular correction. -/
def first (q : Bool) (p : ℝ) : ℝ :=
  if q then ∫ t in (0:ℝ)..2, oddBasis t * halfFirst p t
  else ∫ t in (0:ℝ)..1, tent false t * halfFirst p t

theorem first_nonneg (q : Bool) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ first q p := by
  cases q
  · simp only [first, Bool.false_eq_true, ↓reduceIte]
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    have h : 0 < 1+t := by linarith [ht.1]
    exact mul_nonneg (tent_nonneg false ht) (Real.rpow_nonneg (by positivity) _)
  · exact (first_quad hp).le

/-- Coefficient after factoring out the Lévy density at an even node. -/
def evenCoeff (q : Bool) (n p : ℝ) :=
  ∫ t in (0:ℝ)..1, tent q t * pair n p t

/-- Coefficient after factoring out the Lévy density at an odd node above one. -/
def oddCoeff (q : Bool) (n p : ℝ) :=
  if q then ∫ t in (0:ℝ)..2, oddBasis t * pair n p t
  else evenCoeff false n p

theorem even_nonneg (q : Bool) {n : ℝ} (hn : 2 ≤ n) (p : ℝ) :
    0 ≤ evenCoeff q n p := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have h₁ : 0 < n-t := by linarith [ht.2]
  have h₂ : 0 < n+t := by linarith [ht.1]
  have hn₀ : 0 < n := by linarith
  apply mul_nonneg (tent_nonneg q ht)
  unfold pair
  positivity

theorem odd_nonneg (q : Bool) {n p : ℝ} (hn : n = 3 ∨ 4 ≤ n) (hp : 1 ≤ p) (hp' : p ≤ 3) :
    0 ≤ oddCoeff q n p := by
  cases q
  · exact even_nonneg false (by rcases hn with rfl | h <;> linarith) p
  · exact (odd_interior hn hp hp').le

end NonLocalLib.Application.N14.Quadrature
