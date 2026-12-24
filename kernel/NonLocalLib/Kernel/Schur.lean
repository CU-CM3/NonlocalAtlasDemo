module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schur estimates for a signed correction supported near a boundary

An antisymmetric kernel K is dominated by a symmetric nonnegative
kernel P whose row masses are at most one. The correction integrates
K(x,y)(f(x)+f(y)) in y. Its mean vanishes, and only the L² mass
of the data on active rows enters the bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.Schur

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def correction (μ : Measure X) (K : X → X → ℝ) (f : X → ℝ) (x : X) :=
  ∫ y, K x y * (f x + f y) ∂μ

/-- Row assumptions are required only on the observation measure. -/
structure Envelope (μ : Measure X) (K P : X → X → ℝ) (A : Set X) : Prop where
  active : MeasurableSet A
  kernel : Measurable (Function.uncurry K)
  majorant : Measurable (Function.uncurry P)
  symmetric : ∀ x y, P x y = P y x
  anti : ∀ x y, K x y = - K y x
  positive : ∀ x y, 0 ≤ P x y
  domination : ∀ᵐ z ∂μ.prod μ, |K z.1 z.2| ≤ P z.1 z.2
  row : ∀ᵐ x ∂μ, Integrable (P x) μ ∧ (∫ y, P x y ∂μ) ≤ A.indicator (fun _ => 1) x

variable {K P : X → X → ℝ} {A : Set X} {f : X → ℝ}

private theorem young {k p : ℝ} (dom : |k| ≤ p) (u v r : ℝ) :
    2 * r * (k * (u + v)) ≤ r ^ 2 * p + 2 * (p * u ^ 2 + p * v ^ 2) := by
  have pos := (abs_nonneg k).trans dom
  have h := sq_nonneg (|r| - |u + v|)
  rw [sub_sq, sq_abs, sq_abs] at h
  have bound : r * (k * (u + v)) ≤ |r| * (p * |u + v|) := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dom (abs_nonneg _))
      (abs_nonneg _)
  linarith only [bound, mul_nonneg pos h, mul_nonneg pos (sq_nonneg (u - v))]

omit [MeasurableSpace X] in
private theorem active_bound (A : Set X) (x : X) : A.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- Weight the first variable and integrate the envelope. -/
private theorem weight (h : Envelope μ K P A) {w : X → ℝ}
    (m : Measurable w) (i : Integrable w μ) (pos : ∀ x, 0 ≤ w x) :
    Integrable (fun z : X × X => P z.1 z.2 * w z.1) (μ.prod μ) ∧
    (∫ z : X × X, P z.1 z.2 * w z.1 ∂μ.prod μ) ≤ ∫ x in A, w x ∂μ := by
  let G (z : X × X) := P z.1 z.2 * w z.1
  have meas : Measurable G := h.majorant.mul (m.comp measurable_fst)
  have bound : ∀ᵐ x ∂μ, (∫ y, G (x, y) ∂μ) ≤ A.indicator w x := by
    filter_upwards [h.row] with x hx
    change (∫ y, P x y * w x ∂μ) ≤ A.indicator w x
    rw [integral_mul_const]
    apply le_trans (mul_le_mul_of_nonneg_right hx.2 (pos x))
    by_cases ha : x ∈ A <;> simp [ha]
  have outer : Integrable (fun x => ∫ y, G (x, y) ∂μ) μ := by
    apply (i.indicator h.active).mono' meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [bound] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun y => mul_nonneg (h.positive x y) (pos x))]
    exact hx
  have prod : Integrable G (μ.prod μ) := by
    apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
    refine ⟨h.row.mono fun x hx => hx.1.mul_const (w x), ?_⟩
    have eq (x y : X) : ‖G (x, y)‖ = G (x, y) :=
      Real.norm_of_nonneg (mul_nonneg (h.positive x y) (pos x))
    simp_rw [eq]
    exact outer
  refine ⟨prod, ?_⟩
  rw [integral_prod _ prod, ← integral_indicator h.active]
  exact integral_mono_ae outer (i.indicator h.active) bound

private theorem combination (h : Envelope μ K P A) (m : Measurable f)
    (finite : Integrable (fun x => f x ^ 2) μ) :
    Integrable (fun z : X × X => P z.1 z.2 * (f z.1 ^ 2 + f z.2 ^ 2)) (μ.prod μ) ∧
    (∫ z : X × X, P z.1 z.2 * (f z.1 ^ 2 + f z.2 ^ 2) ∂μ.prod μ) ≤
      2 * ∫ x in A, f x ^ 2 ∂μ := by
  let B (z : X × X) := P z.1 z.2 * f z.1 ^ 2
  obtain ⟨hi, bound⟩ := weight h (m.pow_const (2 : ℕ)) finite (fun _ => sq_nonneg _)
  have split : (fun z : X × X => P z.1 z.2 * (f z.1 ^ 2 + f z.2 ^ 2)) =
      fun z => B z + B z.swap := by
    funext z
    unfold B
    rw [Prod.fst_swap, Prod.snd_swap, h.symmetric z.2 z.1, mul_add]
  rw [split]
  have l : Integrable B (μ.prod μ) := hi
  have r : Integrable (fun z => B z.swap) (μ.prod μ) := l.swap
  refine ⟨l.add r, ?_⟩
  rw [integral_add l r, integral_prod_swap B, two_mul]
  exact add_le_add bound bound

omit [IsFiniteMeasure μ] in
private theorem row_error (p g H : X → ℝ)
    (ip : Integrable p μ) (ig : Integrable g μ) (iH : Integrable H μ)
    (total : (∫ y, p y ∂μ) ≤ 1)
    (dom : ∀ᵐ y ∂μ, ∀ r : ℝ, 2 * r * g y ≤ r ^ 2 * p y + 2 * H y) :
    (∫ y, g y ∂μ) ^ 2 ≤ 2 * ∫ y, H y ∂μ := by
  let r := ∫ y, g y ∂μ
  have left : Integrable (fun y => 2 * r * g y) μ := ig.const_mul _
  have right : Integrable (fun y => r ^ 2 * p y + 2 * H y) μ :=
    (ip.const_mul _).add (iH.const_mul _)
  have h := integral_mono_ae left right (dom.mono fun _ h => h r)
  rw [integral_const_mul, integral_add (ip.const_mul _) (iH.const_mul _),
    integral_const_mul, integral_const_mul] at h
  have minor := mul_le_mul_of_nonneg_left total (sq_nonneg r)
  unfold r at h minor
  linarith only [h, minor]

/-- Conservation of the mean and localization of the L² cost. The
weighted row and column estimates imply the needed integrability. -/
theorem Envelope.estimate (h : Envelope μ K P A) (m : Measurable f)
    (finite : Integrable (fun x => f x ^ 2) μ) :
    Measurable (correction μ K f) ∧
    Integrable (fun x => correction μ K f x ^ 2) μ ∧
    (∫ x, correction μ K f x ∂μ) = 0 ∧
    (∫ x, correction μ K f x ^ 2 ∂μ) ≤ 4 * (∫ x in A, f x ^ 2 ∂μ) ∧
    ∀ᵐ x ∂μ, Integrable (fun y => K x y * (f x + f y)) μ := by
  let H (z : X × X) := P z.1 z.2 * (f z.1 ^ 2 + f z.2 ^ 2)
  let G (z : X × X) := K z.1 z.2 * (f z.1 + f z.2)
  have ig : Measurable G := h.kernel.mul ((m.comp measurable_fst).add (m.comp measurable_snd))
  have md : Measurable (correction μ K f) :=
    ig.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨hi, estimate⟩ := combination h m finite
  have iH : Integrable H (μ.prod μ) := hi
  have ip : Integrable (fun z : X × X => P z.1 z.2) (μ.prod μ) := by
    have := (weight h (measurable_const (a := (1 : ℝ))) (integrable_const _)
      (fun _ => zero_le_one)).1
    simpa only [mul_one] using this
  have dom : ∀ᵐ z ∂μ.prod μ, ∀ r : ℝ, 2 * r * G z ≤
      r ^ 2 * P z.1 z.2 + 2 * H z := by
    filter_upwards [h.domination] with z hz
    intro r
    apply (young hz (f z.1) (f z.2) r).trans_eq
    unfold H
    ring
  have iG : Integrable G (μ.prod μ) := by
    apply ((ip.const_mul (1 / 4 : ℝ)).add (iH.const_mul 2)).mono' ig.aestronglyMeasurable
    filter_upwards [dom] with z hz
    change ‖G z‖ ≤ 1 / 4 * P z.1 z.2 + 2 * H z
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hz (-1 / 2)], by linarith only [hz (1 / 2)]⟩
  have zero : (∫ x, correction μ K f x ∂μ) = 0 := by
    have reverse : (fun z => G z.swap) = fun z => -G z := by
      funext z
      unfold G
      rw [Prod.fst_swap, Prod.snd_swap, h.anti z.2 z.1, add_comm (f z.2), neg_mul]
    have antisymm := integral_prod_swap (μ := μ) (ν := μ) G
    rw [reverse, integral_neg] at antisymm
    change (∫ x, ∫ y, G (x, y) ∂μ ∂μ) = 0
    rw [← integral_prod G iG]
    linarith only [antisymm]
  have rows : ∀ᵐ x ∂μ, correction μ K f x ^ 2 ≤ 2 * ∫ y, H (x, y) ∂μ := by
    filter_upwards [h.row, iG.prod_right_ae, iH.prod_right_ae, Measure.ae_ae_of_ae_prod dom]
      with x hx g d hdom
    exact row_error (P x) (fun y => G (x, y)) (fun y => H (x, y))
      hx.1 g d (hx.2.trans (active_bound A x)) hdom
  have right := iH.integral_prod_left.const_mul (2 : ℝ)
  have left : Integrable (fun x => correction μ K f x ^ 2) μ := by
    apply right.mono' (md.pow_const (2 : ℕ)).aestronglyMeasurable
    filter_upwards [rows] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨md, left, zero, ?_, iG.prod_right_ae⟩
  have total := integral_mono_ae left right rows
  rw [integral_const_mul, ← integral_prod H iH] at total
  exact total.trans ((mul_le_mul_of_nonneg_left estimate zero_le_two).trans_eq (by ring))

end NonLocalLib.Kernel.Schur
