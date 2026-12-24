module

public import NonLocalLib.Application.N9ProjectionUniform
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# N9 · Helmholtz projection at each nonzero frequency

Du and Tian, arXiv:1805.08261v2 (2019), pp. 6–7 and 10.
https://arxiv.org/pdf/1805.08261v2

These formulas retain the viscosity from (2.2) and apply in both
admissible dimensions. Orthogonality gives a contraction with no loss
depending on the number of components.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology

variable {d : ℕ}

open Complex

abbrev Freq (d : ℕ) := Fin d → ℤ
abbrev Vec (d : ℕ) := Fin d → ℂ

def radius (k : Freq d) := Real.sqrt (∑ i, ((k i : ℝ)) ^ 2)

def direction (k : Freq d) (j : Fin d) := (k j : ℝ) / radius k

def dot (k : Freq d) (F : Vec d) : ℂ := ∑ j, (direction k j : ℂ) * F j

def magnitude (F : Vec d) := Real.sqrt (∑ j, ‖F j‖ ^ 2)

variable {k : Freq d} {ν l b : ℝ}

lemma radius_sq (k : Freq d) : radius k ^ 2 = ∑ i, ((k i : ℝ)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma radius_lower (hk : k ≠ 0) : 1 ≤ radius k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have h₁ : 1 ≤ |k i| := by have := abs_pos.mpr hi; omega
  have h₂ : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast h₁
  have h₃ := Finset.single_le_sum (s := Finset.univ) (f := fun j => (k j : ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← radius_sq] at h₃
  have h₄ : 0 ≤ radius k := Real.sqrt_nonneg _
  nlinarith [sq_abs (k i : ℝ)]

lemma direction_unit (hk : k ≠ 0) : ∑ i, direction k i ^ 2 = 1 := by
  simp only [direction, div_pow, ← Finset.sum_div, ← radius_sq]
  exact div_self (sq_pos_of_pos (zero_lt_one.trans_le (radius_lower hk))).ne'

lemma direction_complex (hk : k ≠ 0) :
    (∑ i, (direction k i : ℂ) * direction k i) = 1 := by
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, sq, Complex.ofReal_one] using
    congrArg Complex.ofReal (direction_unit hk)

def perpendicular (k : Freq d) (F : Vec d) : Vec d :=
  fun j => F j - direction k j * dot k F

lemma magnitude_sq (F : Vec d) : magnitude F ^ 2 = ∑ i, ‖F i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma mag_nonneg (F : Vec d) : 0 ≤ magnitude F := Real.sqrt_nonneg _

lemma component_le (F : Vec d) (i : Fin d) : ‖F i‖ ≤ magnitude F := by
  have h₁ : 0 ≤ magnitude F := mag_nonneg _
  have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖F j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← magnitude_sq] at h₂
  nlinarith

lemma orthogonal (hk : k ≠ 0) (F : Vec d) :
    magnitude (perpendicular k F) ^ 2 + ‖dot k F‖ ^ 2 = magnitude F ^ 2 := by
  have e (i : Fin d) :
      ‖perpendicular k F i‖ ^ 2 = ‖F i‖ ^ 2 - 2 * (direction k i * (F i).re) * (dot k F).re
        - 2 * (direction k i * (F i).im) * (dot k F).im
        + direction k i ^ 2 * ‖dot k F‖ ^ 2 := by
    simp only [perpendicular, Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im]
    ring
  have er : (∑ i, direction k i * (F i).re) = (dot k F).re := by
    simp [dot, re_sum]
  have ei : (∑ i, direction k i * (F i).im) = (dot k F).im := by
    simp [dot, im_sum]
  rw [magnitude_sq, magnitude_sq]
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, er, ei, direction_unit hk]
  rw [Complex.sq_norm (dot k F), normSq_apply (dot k F)]
  ring

lemma perpendicular_bound (hk : k ≠ 0) (F : Vec d) :
    magnitude (perpendicular k F) ≤ magnitude F := by
  apply le_of_sq_le_sq _ (mag_nonneg _)
  linarith only [orthogonal hk F, sq_nonneg ‖dot k F‖]

lemma dot_bound (hk : k ≠ 0) (F : Vec d) : ‖dot k F‖ ≤ magnitude F := by
  apply le_of_sq_le_sq _ (mag_nonneg _)
  linarith only [orthogonal hk F, sq_nonneg (magnitude (perpendicular k F))]

/-- A single Fourier block of (2.2). The zero mode is normalized separately. -/
def Block (ν l b : ℝ) (k : Freq d) (F u : Vec d) (p : ℂ) : Prop :=
  (∀ j, (ν : ℂ) * l * u j + I * b * direction k j * p = F j) ∧
    -I * b * dot k u = 0

def speed (ν l : ℝ) (k : Freq d) (F : Vec d) (j : Fin d) : ℂ :=
  (F j - direction k j * dot k F) / ((ν : ℂ) * l)

def pressure (b : ℝ) (k : Freq d) (F : Vec d) : ℂ :=
  -I * dot k F / b

lemma speed_divergence (hk : k ≠ 0) (ν l : ℝ) (F : Vec d) :
    dot k (speed ν l k F) = 0 := by
  change ∑ j, (direction k j : ℂ) * speed ν l k F j = 0
  simp only [speed, ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul, direction_complex hk, one_mul]
  rw [show (∑ j, (direction k j : ℂ) * F j) = dot k F from rfl, sub_self, zero_div]

theorem block_solution (hk : k ≠ 0) (hν : 0 < ν) (hl : 0 < l) (hb : 0 < b) (F : Vec d) :
    Block ν l b k F (speed ν l k F) (pressure b k F) := by
  constructor
  · intro j
    have hv := Complex.ofReal_ne_zero.mpr hν.ne'
    have hL := Complex.ofReal_ne_zero.mpr hl.ne'
    have hB := Complex.ofReal_ne_zero.mpr hb.ne'
    rw [speed, pressure, mul_div_cancel₀ _ (mul_ne_zero hv hL)]
    have he : I * (b : ℂ) * direction k j * (-I * dot k F / b) =
        direction k j * dot k F := by
      calc
        _ = -(I ^ 2) * direction k j * dot k F := by field_simp
        _ = _ := by rw [I_sq, neg_neg, one_mul]
    rw [he, sub_add_cancel]
  · rw [speed_divergence hk, mul_zero]

lemma Block.pressure_eq {F u : Vec d} {p : ℂ} (h : Block ν l b k F u p)
    (hk : k ≠ 0) (hb : 0 < b) : dot k F = I * b * p := by
  have hn : dot k u = 0 := (mul_eq_zero.mp h.2).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr hb.ne'))
  calc
    _ = ∑ i, ((ν : ℂ) * l * (direction k i * u i) +
        ((direction k i : ℂ) * direction k i) * (I * b * p)) := by
      unfold dot
      apply Finset.sum_congr rfl
      intro i _
      rw [← h.1 i]
      ring
    _ = (ν : ℂ) * l * dot k u + (∑ i, (direction k i : ℂ) * direction k i) * (I * b * p) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    _ = _ := by rw [hn, direction_complex hk, mul_zero, zero_add, one_mul]

theorem block_unique {F u v : Vec d} {p q : ℂ} (hk : k ≠ 0)
    (hν : 0 < ν) (hl : 0 < l) (hb : 0 < b)
    (hu : Block ν l b k F u p) (hv : Block ν l b k F v q) :
    u = v ∧ p = q := by
  have hp : p = q := mul_left_cancel₀ (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'))
    ((hu.pressure_eq hk hb).symm.trans (hv.pressure_eq hk hb))
  subst q
  refine ⟨?_,rfl⟩
  funext j
  exact mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hν.ne')
    (Complex.ofReal_ne_zero.mpr hl.ne')) (add_right_cancel ((hu.1 j).trans (hv.1 j).symm))


lemma magnitude_scale (x : ℝ) (F : Vec d) :
    magnitude (fun j => (x : ℂ) * F j) = |x| * magnitude F := by
  unfold magnitude
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg |x|), Real.sqrt_sq (abs_nonneg x)]

lemma speed_formula (ν l : ℝ) (k : Freq d) (F : Vec d) :
    speed ν l k F = fun j => (↑(1 / l / ν) : ℂ) * perpendicular k F j := by
  funext j
  simp only [speed, perpendicular, ofReal_div, ofReal_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma pressure_formula (b : ℝ) (k : Freq d) (F : Vec d) :
    pressure b k F = (↑(1 / b) : ℂ) * (-I * dot k F) := by
  simp only [pressure, ofReal_div, ofReal_one]
  simp only [div_eq_mul_inv]
  ring

lemma speed_norm (hk : k ≠ 0) (hν : 0 < ν) (hl : 0 < l) (F : Vec d) :
    magnitude (speed ν l k F) ≤ (1 / l / ν) * magnitude F := by
  rw [speed_formula, magnitude_scale, abs_of_pos (by positivity : 0 < 1/l/ν)]
  exact mul_le_mul_of_nonneg_left (perpendicular_bound hk F) (by positivity)

lemma pressure_norm (hk : k ≠ 0) (hb : 0 < b) (F : Vec d) :
    ‖pressure b k F‖ ≤ (1 / b) * magnitude F := by
  rw [pressure_formula, norm_mul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / b)]
  exact mul_le_mul_of_nonneg_left (dot_bound hk F) (by positivity)

lemma speed_error (hk : k ≠ 0) (hν : 0 < ν) (l m : ℝ) (F : Vec d) :
    magnitude (speed ν l k F - speed ν m k F) ≤ |1 / l - 1 / m| / ν * magnitude F := by
  have e : speed ν l k F - speed ν m k F =
      fun j => (↑((1/l - 1/m)/ν) : ℂ) * perpendicular k F j := by
    rw [speed_formula, speed_formula]
    funext j
    simp only [Pi.sub_apply, sub_div, ofReal_sub, sub_mul]
  rw [e, magnitude_scale, abs_div, abs_of_pos hν]
  exact mul_le_mul_of_nonneg_left (perpendicular_bound hk F) (by positivity)

lemma pressure_error (hk : k ≠ 0) (b c : ℝ) (F : Vec d) :
    ‖pressure b k F - pressure c k F‖ ≤ |1 / b - 1 / c| * magnitude F := by
  rw [pressure_formula, pressure_formula, ← sub_mul, ← ofReal_sub, norm_mul, norm_mul,
    norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (dot_bound hk F) (by positivity)

#print axioms orthogonal
#print axioms block_solution
#print axioms block_unique
#print axioms speed_error
#print axioms pressure_error

end NonLocalLib.Application.N9.LocalLimit
