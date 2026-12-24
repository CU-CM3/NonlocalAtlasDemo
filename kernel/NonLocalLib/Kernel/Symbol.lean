module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Scalar and directional diffusion symbols

The basic summand is 1 − cos θ. The same inequalities can be integrated
against a singular kernel or applied to a finite weighted stencil. Only a
subset of the stencil must be in the principal phase interval.
-/

@[expose] public section
namespace NonLocalLib.Kernel.Symbol
open Real

/-- The nonnegative part of the even Fourier multiplier. -/
noncomputable def gap (x : ℝ) : ℝ := 1 - cos x

theorem nonneg (x : ℝ) : 0 ≤ gap x := sub_nonneg.mpr (cos_le_one x)

theorem upper (x : ℝ) : gap x ≤ x ^ 2 / 2 := by
  unfold gap
  linarith only [one_sub_sq_div_two_le_cos (x := x)]

theorem lower {x : ℝ} (h : |x| ≤ π) : 2 / π ^ 2 * x ^ 2 ≤ gap x := by
  unfold gap
  linarith only [cos_le_one_sub_mul_cos_sq h]

/-- The fourth-order defect bound is global, without a cutoff in frequency. -/
theorem defect (x : ℝ) :
    0 ≤ x ^ 2 / 2 - gap x ∧ x ^ 2 / 2 - gap x ≤ x ^ 4 / 24 := by
  refine ⟨sub_nonneg.mpr (upper x), ?_⟩
  unfold gap
  linarith only [cos_le_one_sub_sq_div_two_add_pow_four x]

theorem half_period (x : ℝ) : gap x + gap (x - π) = 2 := by
  rw [gap, gap, cos_sub_pi]
  ring

/-- An active non-resonant projected bond rules out a zero mode. -/
theorem directional_pos {ι : Type*} (s : Finset ι) (w phase proj : ι → ℝ)
    (positive : ∀ i ∈ s, 0 < w i)
    (active : ∃ i ∈ s, cos (phase i) < 1 ∧ proj i ≠ 0) :
    0 < ∑ i ∈ s, w i * gap (phase i) * proj i ^ 2 := by
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (mul_nonneg (positive i hi).le (sub_nonneg.mpr (cos_le_one _)))
      (sq_nonneg _)
  · obtain ⟨i, hi, hphase, hp⟩ := active
    exact ⟨i, hi, mul_pos (mul_pos (positive i hi) (sub_pos.mpr hphase)) (sq_pos_of_ne_zero hp)⟩

variable {ι : Type*}

/-- Compare the directional symbol with its quadratic moment, with a
computable fourth-moment error for arbitrary phases. -/
theorem quadratic_defect (s : Finset ι) (w phase proj : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    let D := ∑ i ∈ s, w i * gap (phase i) * proj i ^ 2
    let Q := ∑ i ∈ s, w i * (phase i ^ 2 / 2) * proj i ^ 2
    D ≤ Q ∧ Q - D ≤ ∑ i ∈ s, w i * (phase i ^ 4 / 24) * proj i ^ 2 := by
  dsimp only
  constructor
  · exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (upper _) (hw i hi)) (sq_nonneg _)
  · rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← sub_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (defect _).2 (hw i hi)) (sq_nonneg _)

/-- Any principal-phase subset supplies a quantitative coercivity constant.
The other nodes can resonate. -/
theorem directional_lower {t s : Finset ι} (ht : t ⊆ s) (w phase proj : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ t, |phase i| ≤ π) :
    2 / π ^ 2 * (∑ i ∈ t, w i * phase i ^ 2 * proj i ^ 2) ≤
      ∑ i ∈ s, w i * gap (phase i) * proj i ^ 2 := by
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg ht (f := fun i =>
    w i * gap (phase i) * proj i ^ 2) (fun i hi _ =>
      mul_nonneg (mul_nonneg (hw i hi) (nonneg _)) (sq_nonneg _)))
  apply Finset.sum_le_sum
  intro i hi
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (lower (hp i hi)) (hw i (ht hi))) (sq_nonneg (proj i)))
  ring

end NonLocalLib.Kernel.Symbol
