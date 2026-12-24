module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# N7 · Local approximation mechanisms in Du–Yin, §5

All cell coordinates start at zero. The results concern exact integrals
and approximation spaces. Reproducing a Galerkin table also requires
the nonlocal assembly and the linear solve.
-/
@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7Cells

open MeasureTheory

lemma quadratic (a b c h : ℝ) :
    (∫ t in (0 : ℝ)..h, (a * t ^ 2 + b * t + c) ^ 2) =
      a ^ 2 * h ^ 5 / 5 + a * b * h ^ 4 / 2 + (b ^ 2 + 2 * a * c) * h ^ 3 / 3 +
        b * c * h ^ 2 + c ^ 2 * h := by
  have eq (t : ℝ) : (a * t ^ 2 + b * t + c) ^ 2 =
      a ^ 2 * t ^ 4 + 2 * a * b * t ^ 3 + (b ^ 2 + 2 * a * c) * t ^ 2 +
        2 * b * c * t ^ 1 + c ^ 2 := by ring
  simp_rw [eq]
  have ci {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 h :=
    hf.intervalIntegrable _ _
  repeat rw [intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

-- claim: N7-result-5@1
/-- Example 1, Table 1. The best affine L² error for the quadratic
polynomial on one cell has square h⁵/180. Its derivative error has square
h³/3. Summing over 1/h uniform cells predicts the two scales in the
table. This does not equate the Galerkin solution with the projection
or certify the reported condition numbers. -/
theorem quadraticBest {h : ℝ} (hh : 0 < h) :
    (∀ b c : ℝ, h ^ 5 / 180 ≤ ∫ t in (0 : ℝ)..h, (t ^ 2 + b * t + c) ^ 2) ∧
    (∫ t in (0 : ℝ)..h, (t ^ 2 - h * t + h ^ 2 / 6) ^ 2) = h ^ 5 / 180 ∧
    (∫ t in (0 : ℝ)..h, (2 * t - h) ^ 2) = h ^ 3 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro b c
    have hi := quadratic 1 b c h
    simp only [one_mul] at hi
    rw [hi]
    have s₁ := mul_nonneg (pow_nonneg hh.le 3) (sq_nonneg (b + h))
    have s₂ := mul_nonneg hh.le (sq_nonneg (c + b * h / 2 + h ^ 2 / 3))
    linarith
  · have hi := quadratic 1 (-h) (h ^ 2 / 6) h
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hi
    rw [hi]
    ring
  · have hi := quadratic 0 2 (-h) h
    simp only [zero_mul, zero_add, ← sub_eq_add_neg] at hi
    rw [hi]
    ring

#print axioms quadraticBest

-- claim: N7-result-6@1
/-- Example 2, Tables 4–5. A unit slope jump at θh, 0 ≤ θ ≤ 1,
has squared interpolation error h³ θ² (1−θ)² / 3. This term disappears
when the interface is a mesh node. Only the kink is modeled here,
not the random mesh or the smooth part of the solution. -/
theorem interfaceKink {h θ : ℝ} (hh : 0 < h) (ha : 0 ≤ θ) (hb : θ ≤ 1) :
    (∫ t in (0 : ℝ)..h, (max (t - θ * h) 0 - (1 - θ) * t) ^ 2) =
      h ^ 3 * θ ^ 2 * (1 - θ) ^ 2 / 3 := by
  have hz := mul_nonneg ha hh.le
  have hq := mul_le_of_le_one_left hh.le hb
  let f (t : ℝ) := (max (t - θ * h) 0 - (1 - θ) * t) ^ 2
  have hc : Continuous f := by unfold f; fun_prop
  change (∫ t in (0 : ℝ)..h, f t) = _
  have lo : (∫ t in (0 : ℝ)..θ * h, f t) =
      ∫ t in (0 : ℝ)..θ * h, (0 * t ^ 2 + (θ - 1) * t + 0) ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hz]
    intro x hx
    unfold f
    rw [max_eq_right (sub_nonpos.mpr hx.2)]
    ring
  let g (t : ℝ) := (0 * t ^ 2 + θ * t + -(θ * h)) ^ 2
  have hi : (∫ t in θ * h..h, f t) = ∫ t in θ * h..h, g t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hq]
    intro x hx
    unfold f g
    rw [max_eq_left (sub_nonneg.mpr hx.1)]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (θ * h)) (hc.intervalIntegrable (θ * h) h), lo, hi]
  have hg : Continuous g := by unfold g; fun_prop
  have hj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 (θ * h)) (hg.intervalIntegrable (θ * h) h)
  unfold g at *
  rw [quadratic, quadratic] at hj
  rw [quadratic]
  linarith

#print axioms interfaceKink

-- claim: N7-result-7@1
/-- Example 3, Tables 6–7. For any continuous profile with a uniform
first-order Taylor remainder, the squared interpolation error on a
cell is bounded by M² h⁵/120. The mesh can be nonuniform. This does
not derive the regularity from the triangular kernel or verify the
estimated numerical errors against finer-grid solutions. -/
theorem smoothCell {h M : ℝ} (hh : 0 < h) (f d : ℝ → ℝ)
    (hc : Continuous f)
    (rem : ∀ x ∈ Set.Icc 0 h, ∀ y ∈ Set.Icc 0 h,
      |f y - f x - d x * (y - x)| ≤ M / 2 * (y - x) ^ 2) :
    (∫ x in (0 : ℝ)..h, ((h - x) / h * f 0 + x / h * f h - f x) ^ 2)
      ≤ M ^ 2 * h ^ 5 / 120 := by
  let r (x : ℝ) := -(M / 2) * x ^ 2 + M * h / 2 * x + 0
  have hr : (∫ x in (0 : ℝ)..h, r x ^ 2) = M ^ 2 * h ^ 5 / 120 := by
    unfold r
    rw [quadratic]
    ring
  rw [← hr]
  apply intervalIntegral.integral_mono_on hh.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold r; fun_prop) _ _)
  intro x hx
  apply sq_le_sq.mpr
  apply le_trans _ (le_abs_self (r x))
  have eq :
      (h - x) / h * f 0 + x / h * f h - f x =
      (h - x) / h * (f 0 - f x - d x * (0 - x)) +
      x / h * (f h - f x - d x * (h - x)) := by
    field_simp
    ring
  have ha := div_nonneg (sub_nonneg.mpr hx.2) hh.le
  have hb := div_nonneg hx.1 hh.le
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left (rem x hx 0 ⟨le_rfl, hh.le⟩) ha)
    (mul_le_mul_of_nonneg_left (rem x hx h ⟨hh.le, le_rfl⟩) hb)).trans_eq ?_
  unfold r
  field_simp
  ring

#print axioms smoothCell

end NonLocalLib.Application.N7Cells
