module

public import NonLocalLib.Application.S15
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · The full Cartesian stencil

Du, Tao, Tian and Yang (2019), pp. 611–613, equations (3.2)–(3.5)
and the proof of Lemma 3.5. https://doi.org/10.1093/imanum/dry011

The nonzero grid indices range over the entire box needed to interpolate
on the open ball. In particular, a hat whose support cuts the ball still
contributes when its center lies outside. Truncating by the centers alone
would change the operator proved exact here.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments

variable {d N : ℕ} {h R : ℝ}

/-- The integer positions along an axis of the full Cartesian stencil. -/
abbrev Axis (N : ℕ) := ↥(Finset.Icc (-(N : ℤ)) (N : ℤ))

abbrev Box (d N : ℕ) := Fin d → Axis N

/-- The center does not contribute and its coefficient need not be integrable. -/
abbrev Stencil (d N : ℕ) := {p : Box d N // ∃ j, (p j : ℤ) ≠ 0}

/-- The physical displacement, with spacing h in each direction. -/
def point (h : ℝ) (p : Box d N) (j : Fin d) : ℝ := h * (p j : ℤ)

def offset (h : ℝ) (p : Stencil d N) : Fin d → ℝ := point h p.val

def hat (h : ℝ) (i : Axis N) (t : ℝ) : ℝ := max (1 - |t / h - (i : ℤ)|) 0

def tensor (h : ℝ) (p : Box d N) (y : Fin d → ℝ) : ℝ :=
  ∏ j, hat h (p j) (y j)

def basis (h : ℝ) (p : Stencil d N) (y : Fin d → ℝ) : ℝ :=
  tensor h p.val y

/-- Linear interpolation at t uses the two integer neighbors of t / h. -/
lemma axis_sum {t : ℝ} (hh : 0 < h) (ht : |t| < (N : ℝ) * h)
    (f : Axis N → ℝ) :
    ∃ a b : Axis N, (a : ℤ) = ⌊t / h⌋ ∧ (b : ℤ) = ⌊t / h⌋ + 1 ∧
    ∑ i : Axis N, f i * hat h i t =
      f a * (1 - (t / h - (a : ℤ))) + f b * (t / h - (a : ℤ)) := by
  have hs : |t / h| < (N : ℝ) := by
    rw [abs_div, abs_of_pos hh]
    exact (div_lt_iff₀ hh).2 ht
  have lo : -(N : ℤ) ≤ ⌊t / h⌋ := Int.le_floor.mpr (by
    push_cast
    exact (abs_lt.mp hs).1.le)
  have hi : ⌊t / h⌋ < (N : ℤ) := Int.floor_lt.mpr (by
    push_cast
    exact (abs_lt.mp hs).2)
  let a : Axis N := ⟨⌊t / h⌋, Finset.mem_Icc.mpr ⟨lo, hi.le⟩⟩
  let b : Axis N := ⟨⌊t / h⌋ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have ha : (a : ℤ) = ⌊t / h⌋ := rfl
  have hb : (b : ℤ) = ⌊t / h⌋ + 1 := rfl
  have hab : a ≠ b := fun h' => by have := congrArg Subtype.val h'; omega
  have hl := Int.floor_le (t / h)
  have hu := Int.lt_floor_add_one (t / h)
  have hat_a : hat h a t = 1 - (t / h - (a : ℤ)) := by
    rw [hat, ha, abs_of_nonneg (sub_nonneg.mpr hl), max_eq_left (by linarith)]
  have hat_b : hat h b t = t / h - (a : ℤ) := by
    rw [hat, ha, hb, Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith),
      max_eq_left (by linarith)]
    ring
  refine ⟨a, b, ha, hb, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ {a,b}) ?_, Finset.sum_pair hab, hat_a, hat_b]
  intro i _ hne
  have ia : (i : ℤ) ≠ ⌊t / h⌋ := fun hi => hne (by simp [show i = a from Subtype.ext hi])
  have ib : (i : ℤ) ≠ ⌊t / h⌋ + 1 := fun hi => hne (by simp [show i = b from Subtype.ext hi])
  have he : 1 ≤ |t / h - (i : ℤ)| := by
    rcases lt_or_gt_of_ne ia with h' | h'
    · have hi' : ((i : ℤ) : ℝ) + 1 ≤ (⌊t / h⌋ : ℝ) :=
        by exact_mod_cast (show (i : ℤ) + 1 ≤ ⌊t / h⌋ by omega)
      exact le_trans (by linarith) (le_abs_self _)
    · have hi' : (⌊t / h⌋ : ℝ) + 2 ≤ ((i : ℤ) : ℝ) :=
        by exact_mod_cast (show ⌊t / h⌋ + 2 ≤ (i : ℤ) by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  rw [hat, max_eq_right (sub_nonpos.mpr he), mul_zero]

lemma partition {t : ℝ} (hh : 0 < h) (ht : |t| < (N : ℝ) * h) :
    ∑ i : Axis N, hat h i t = 1 := by
  obtain ⟨a, b, _, _, he⟩ := axis_sum hh ht (fun _ => 1)
  simpa only [one_mul, sub_add_cancel] using he

/-- The absolute value is affine on an axis cell, including cells touching zero. -/
lemma reproduce_abs {t : ℝ} (hh : 0 < h) (ht : |t| < (N : ℝ) * h) :
    ∑ i : Axis N, |h * (i : ℤ)| * hat h i t = |t| := by
  obtain ⟨a, b, ha, hb, he⟩ := axis_sum hh ht (fun i => |h * (i : ℤ)|)
  have hl := Int.floor_le (t / h)
  have hu := Int.lt_floor_add_one (t / h)
  rw [he, ha, hb, Int.cast_add, Int.cast_one, abs_mul, abs_mul, abs_of_pos hh,
    show |t| = h * |t / h| by rw [abs_div, abs_of_pos hh, mul_div_cancel₀ _ hh.ne']]
  by_cases hp : 0 ≤ ⌊t / h⌋
  · have h' : (0 : ℝ) ≤ ⌊t / h⌋ := by exact_mod_cast hp
    rw [abs_of_nonneg h', abs_of_nonneg (by linarith : (0 : ℝ) ≤ ⌊t / h⌋ + 1),
      abs_of_nonneg (h'.trans hl)]
    ring
  · have h' : (⌊t / h⌋ : ℝ) + 1 ≤ 0 :=
      by exact_mod_cast (show ⌊t / h⌋ + 1 ≤ 0 by omega)
    rw [abs_of_nonpos (by linarith : (⌊t / h⌋ : ℝ) ≤ 0), abs_of_nonpos h',
      abs_of_nonpos (hu.le.trans h')]
    ring

/-- Tensor-product interpolation reproduces the absolute value of each coordinate. -/
lemma reproduce_coordinate (hh : 0 < h) {y : Fin d → ℝ}
    (hy : ∀ j, |y j| < (N : ℝ) * h) (k : Fin d) :
    ∑ p : Box d N, |point h p k| * tensor h p y = |y k| := by
  let f (j : Fin d) (i : Axis N) :=
    (if j = k then |h * (i : ℤ)| else 1) * hat h i (y j)
  have hv (j : Fin d) : ∑ i, f j i = if j = k then |y j| else 1 := by
    by_cases hj : j = k
    · simp only [f, ite_eq_left hj]
      exact reproduce_abs hh (hy j)
    · simp only [f, ite_eq_right hj, one_mul]
      exact partition hh (hy j)
  have hp (p : Box d N) : ∏ j, f j (p j) = |point h p k| * tensor h p y := by
    simp only [f, Finset.prod_mul_distrib]
    rw [Fintype.prod_ite_eq' k (fun j => |h * (p j : ℤ)|)]
    rfl
  calc
    _ = ∑ p : Box d N, ∏ j, f j (p j) := Finset.sum_congr rfl fun p _ => (hp p).symm
    _ = ∏ j, ∑ i, f j i := (Fintype.prod_sum f).symm
    _ = |y k| := by
      simp only [hv]
      exact Fintype.prod_ite_eq' k (fun j => |y j|)

/-- Removing the center preserves exact interpolation of the one-norm. -/
theorem reproduce_oneNorm (hh : 0 < h) {y : Fin d → ℝ}
    (hy : ∀ j, |y j| < (N : ℝ) * h) :
    ∑ p : Stencil d N, oneNorm (offset h p) * basis h p y = oneNorm y := by
  let f (p : Box d N) := oneNorm (point h p) * tensor h p y
  let P (p : Box d N) := ∃ j, (p j : ℤ) ≠ 0
  have hz : ∑ p : {p : Box d N // ¬ P p}, f p.val = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have he (j : Fin d) : (p.val j : ℤ) = 0 :=
      Classical.byContradiction fun hj => p.property ⟨j, hj⟩
    simp [f, oneNorm, point, he]
  have hs := Fintype.sum_subtype_add_sum_subtype P f
  rw [hz, add_zero] at hs
  calc
    _ = ∑ p : Box d N, f p := hs
    _ = ∑ j, ∑ p : Box d N, |point h p j| * tensor h p y := by
      simp only [f, oneNorm, Finset.sum_mul]
      exact Finset.sum_comm
    _ = oneNorm y := Finset.sum_congr rfl fun j _ => reproduce_coordinate hh hy j

lemma coord_sq_le (y : Fin d → ℝ) (j : Fin d) : (y j) ^ 2 ≤ lengthSq y :=
  Finset.single_le_sum (f := fun k => (y k) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma lengthSq_nonneg (y : Fin d → ℝ) : 0 ≤ lengthSq y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma oneNorm_nonneg (y : Fin d → ℝ) : 0 ≤ oneNorm y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma offset_pos (hh : 0 < h) (p : Stencil d N) :
    0 < lengthSq (offset h p) ∧ 0 < oneNorm (offset h p) := by
  obtain ⟨j, hj⟩ := p.property
  have hz : offset h p j ≠ 0 := mul_ne_zero hh.ne' (by exact_mod_cast hj)
  exact ⟨(sq_pos_of_ne_zero hz).trans_le (coord_sq_le _ j),
    (abs_pos.mpr hz).trans_le (Finset.single_le_sum (f := fun k => |offset h p k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))⟩

lemma basis_nonneg (h : ℝ) (p : Stencil d N) (y : Fin d → ℝ) :
    0 ≤ basis h p y := by
  unfold basis tensor
  apply Finset.prod_nonneg
  exact fun _ _ => le_max_right _ _

lemma W_nonneg (y : Fin d → ℝ) : 0 ≤ W y :=
  div_nonneg (lengthSq_nonneg y) (oneNorm_nonneg y)

lemma lengthSq_measurable : Measurable (lengthSq (κ := Fin d)) := by
  apply Continuous.measurable
  unfold lengthSq
  fun_prop

lemma W_measurable : Measurable (W (κ := Fin d)) := by
  have h₁ : Continuous (oneNorm (κ := Fin d)) := by
    unfold oneNorm
    fun_prop
  exact lengthSq_measurable.div h₁.measurable

lemma basis_measurable (h : ℝ) (p : Stencil d N) : Measurable (basis h p) := by
  apply Continuous.measurable
  unfold basis tensor hat
  fun_prop

lemma reproduce_ae {μ : Measure (Fin d → ℝ)} (hh : 0 < h) (hR : 0 < R)
    (hN : R ≤ (N : ℝ) * h) (hμ : ∀ᵐ y ∂μ, lengthSq y < R ^ 2) :
    ∀ᵐ y ∂μ, ∑ p : Stencil d N, oneNorm (offset h p) * basis h p y = oneNorm y := by
  filter_upwards [hμ] with y hy
  apply reproduce_oneNorm hh
  intro j
  have hc := (coord_sq_le y j).trans_lt hy
  have hj : |y j| < R := by nlinarith [sq_abs (y j)]
  exact hj.trans_le hN

/-- Integrability follows from the second moment. No integrable first moment or
finite total mass of the kernel is required, even in a cell meeting zero. -/
theorem basis_integrable {μ : Measure (Fin d → ℝ)} (hh : 0 < h)
    (hint : Integrable lengthSq μ)
    (hφ : ∀ᵐ y ∂μ, ∑ p : Stencil d N, oneNorm (offset h p) * basis h p y = oneNorm y)
    (p : Stencil d N) :
    Integrable (fun y => basis h p y * W y) μ := by
  have hpos := (offset_pos hh p).2
  refine (hint.const_mul (oneNorm (offset h p))⁻¹).mono'
    ((basis_measurable h p).mul W_measurable).aestronglyMeasurable ?_
  filter_upwards [hφ] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (basis_nonneg _ _ _) (W_nonneg _)),
    ← div_eq_inv_mul, le_div_iff₀ hpos]
  calc
    _ = oneNorm (offset h p) * basis h p y * W y := by ring
    _ ≤ (∑ q : Stencil d N, oneNorm (offset h q) * basis h q y) * W y :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun q =>
        oneNorm (offset h q) * basis h q y)
          (fun _ _ => mul_nonneg (oneNorm_nonneg _) (basis_nonneg _ _ _))
          (Finset.mem_univ p)) (W_nonneg y)
    _ = lengthSq y := by rw [hy, oneNorm_mul_W]

#print axioms reproduce_oneNorm
#print axioms basis_integrable

end NonLocalLib.Application.S15.Cartesian
