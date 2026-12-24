module

public import NonLocalLib.Application.N9ProjectionDiffusion
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# N9 · Solving each Fourier system in dimension three

Du and Tian, arXiv:1805.08261v2 (2019), pp. 6–7 and 10.
https://arxiv.org/pdf/1805.08261v2

Use the pressure and projected velocity in (3.10) and (3.14), keeping
the positive viscosity from (2.2) explicit.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.FixedHorizon
open MeasureTheory Set Real Filter Topology

variable {δ β ε c A : ℝ}

open Complex

abbrev Freq := Fin 3 → ℤ
abbrev Triple := Fin 3 → ℂ

def radius (k : Freq) := Real.sqrt (∑ i, ((k i : ℝ)) ^ 2)

def direction (k : Freq) (j : Fin 3) := (k j : ℝ) / radius k

def dot (k : Freq) (F : Triple) : ℂ := ∑ j, (direction k j : ℂ) * F j

def magnitude (F : Triple) := Real.sqrt (∑ j, ‖F j‖ ^ 2)

variable {k : Freq} {ν l b : ℝ}

lemma radius_sq (k : Freq) : radius k ^ 2 = ∑ i, ((k i : ℝ)) ^ 2 :=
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

lemma direction_le (hk : k ≠ 0) (i : Fin 3) : |direction k i| ≤ 1 := by
  have hs := Finset.single_le_sum (s := Finset.univ) (f := fun j => direction k j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [direction_unit hk] at hs
  nlinarith [sq_abs (direction k i)]

lemma magnitude_sq (F : Triple) : magnitude F ^ 2 = ∑ i, ‖F i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma component_le (F : Triple) (i : Fin 3) : ‖F i‖ ≤ magnitude F := by
  have h₁ : 0 ≤ magnitude F := Real.sqrt_nonneg _
  have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖F j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← magnitude_sq] at h₂
  nlinarith

lemma dot_bound (hk : k ≠ 0) (F : Triple) : ‖dot k F‖ ≤ magnitude F := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |direction k j|)
    (fun j => ‖F j‖)
  simp only [sq_abs, direction_unit hk, one_mul, ← magnitude_sq] at hs
  have h₀ : 0 ≤ magnitude F := Real.sqrt_nonneg _
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith

/-- A single Fourier block of (2.2). The zero mode is normalized separately. -/
def Block (ν l b : ℝ) (k : Freq) (F u : Triple) (p : ℂ) : Prop :=
  (∀ j, (ν : ℂ) * l * u j + I * b * direction k j * p = F j) ∧
    -I * b * dot k u = 0

def speed (ν l : ℝ) (k : Freq) (F : Triple) (j : Fin 3) : ℂ :=
  (F j - direction k j * dot k F) / ((ν : ℂ) * l)

def pressure (b : ℝ) (k : Freq) (F : Triple) : ℂ :=
  -I * dot k F / b

lemma speed_divergence (hk : k ≠ 0) (ν l : ℝ) (F : Triple) :
    dot k (speed ν l k F) = 0 := by
  change ∑ j, (direction k j : ℂ) * speed ν l k F j = 0
  simp only [speed, ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul, direction_complex hk, one_mul]
  rw [show (∑ j, (direction k j : ℂ) * F j) = dot k F from rfl, sub_self, zero_div]

theorem block_solution (hk : k ≠ 0) (hν : 0 < ν) (hl : 0 < l) (hb : 0 < b) (F : Triple) :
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

lemma Block.pressure_eq {F u : Triple} {p : ℂ} (h : Block ν l b k F u p)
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

theorem block_unique {F u v : Triple} {p q : ℂ} (hk : k ≠ 0)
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

lemma speed_bound (hk : k ≠ 0) (hν : 0 < ν) {L : ℝ} (hL : 0 < L) (hl : L ≤ l)
    (F : Triple) (i : Fin 3) :
    ‖speed ν l k F i‖ ≤ (2 / (ν * L)) * magnitude F := by
  have hn := hL.trans_le hl
  have h₀ : 0 ≤ magnitude F := Real.sqrt_nonneg _
  have h₁ : ‖(direction k i : ℂ) * dot k F‖ ≤ magnitude F := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (direction_le hk i)).trans (dot_bound hk F)
  rw [speed, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hν, abs_of_pos hn, div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (mul_le_mul_of_nonneg_left hl hν.le)
  exact (norm_sub_le _ _).trans (by linarith [component_le F i])

lemma pressure_bound {B : ℝ} (hk : k ≠ 0) (hB : 0 < B)
    (hb : B * radius k ^ β ≤ b) (F : Triple) :
    ‖pressure b k F‖ ≤ B⁻¹ * (radius k ^ (-β) * magnitude F) := by
  have hr := zero_lt_one.trans_le (radius_lower hk)
  have hp : 0 < B * radius k ^ β := by positivity
  have h₀ := hp.trans_le hb
  have hm : 0 ≤ magnitude F := Real.sqrt_nonneg _
  rw [pressure, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h₀]
  refine (div_le_div₀ hm (dot_bound hk F) hp hb).trans_eq ?_
  rw [Real.rpow_neg hr.le, div_eq_inv_mul, mul_inv, mul_assoc]

#print axioms block_solution
#print axioms block_unique
#print axioms speed_bound
#print axioms pressure_bound

end NonLocalLib.Application.N9.FixedHorizon
