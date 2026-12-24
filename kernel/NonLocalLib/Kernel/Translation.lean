module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Translation differences and odd vector kernels

Use increments z and endpoints x + z. Antisymmetry is used only after taking
a difference. This allows singular kernels whose individual rows are not
absolutely integrable. The vertex measure is translation invariant. The
increment measure is invariant under sign reversal.
-/

@[expose] public section

open MeasureTheory Function
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel.Translation

variable {X E : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ ν : Measure X} {f : X → ℝ} {φ K : X → E} {B : ℝ}

/-- Vector integrand with the jump taken before multiplication by the kernel. -/
def slope (K : X → E) (f : X → ℝ) (x z : X) : E := (f (x + z) - f x) • K z

def gradient (ν : Measure X) (K : X → E) (f : X → ℝ) (x : X) : E :=
  ∫ z, slope K f x z ∂ν

def trace (K φ : X → E) (x z : X) : ℝ := ⟪φ (x + z) - φ x, K z⟫

def divergence (ν : Measure X) (K φ : X → E) (x : X) : ℝ :=
  ∫ z, trace K φ x z ∂ν

theorem measurable_slope (hf : StronglyMeasurable f) (hk : StronglyMeasurable K) :
    StronglyMeasurable (uncurry (slope K f)) :=
  ((hf.comp_measurable (measurable_fst.add measurable_snd)).sub
    (hf.comp_measurable measurable_fst)).smul (hk.comp_measurable measurable_snd)

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem slope_norm (K : X → E) (f : X → ℝ) (x z : X) :
    ‖slope K f x z‖ = |f (x + z) - f x| * ‖K z‖ := by
  rw [slope, norm_smul, Real.norm_eq_abs]

theorem integrable_slope (hf : StronglyMeasurable f) (hk : StronglyMeasurable K)
    (h : Integrable (fun p : X × X => |f (p.1 + p.2) - f p.1| * ‖K p.2‖) (μ.prod ν)) :
    Integrable (uncurry (slope K f)) (μ.prod ν) := by
  apply h.mono' (measurable_slope hf hk).aestronglyMeasurable
  filter_upwards with p
  exact (slope_norm K f p.1 p.2).le

theorem trace_integrable {d : X → ℝ} (hφ : StronglyMeasurable φ) (hk : StronglyMeasurable K)
    (hd : Integrable d ν) (hdom : ∀ x z, ‖φ (x + z) - φ x‖ * ‖K z‖ ≤ d z) (x : X) :
    Integrable (trace K φ x) ν := by
  have ht : StronglyMeasurable (trace K φ x) :=
    ((hφ.comp_measurable (measurable_const.add measurable_id)).sub
      stronglyMeasurable_const).inner hk
  apply hd.mono' ht.aestronglyMeasurable
  filter_upwards with z
  exact (norm_inner_le_norm (φ (x + z) - φ x) (K z)).trans (hdom x z)

theorem test_integrable {d : X → ℝ} (hf : Integrable f μ) (hφ : StronglyMeasurable φ)
    (hk : StronglyMeasurable K) (hd : Integrable d ν)
    (hdom : ∀ x z, ‖φ (x + z) - φ x‖ * ‖K z‖ ≤ d z) :
    Integrable (fun p : X × X => f p.1 * trace K φ p.1 p.2) (μ.prod ν) := by
  have ht : StronglyMeasurable (uncurry (trace K φ)) :=
    ((hφ.comp_measurable (measurable_fst.add measurable_snd)).sub
      (hφ.comp_measurable measurable_fst)).inner (hk.comp_measurable measurable_snd)
  apply (hf.norm.mul_prod hd).mono' (hf.1.comp_fst.mul ht.aestronglyMeasurable)
  filter_upwards with p
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm (φ (p.1 + p.2) - φ p.1) (K p.2)).trans (hdom p.1 p.2))
    (norm_nonneg _)

omit [MeasurableAdd₂ X] in
theorem paired_integrable (hφ : StronglyMeasurable φ) (hb : ∀ x, ‖φ x‖ ≤ B)
    (h : Integrable (uncurry (slope K f)) (μ.prod ν)) :
    Integrable (fun p : X × X => ⟪φ p.1, slope K f p.1 p.2⟫) (μ.prod ν) := by
  apply (h.norm.const_mul B).mono' (hφ.aestronglyMeasurable.comp_fst.inner h.1)
  filter_upwards with p
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb p.1) (norm_nonneg _))

section Translation

variable [μ.IsAddRightInvariant]

/-- Transpose one translation difference at a fixed increment. -/
theorem shift (hf : Integrable f μ) (hφ : StronglyMeasurable φ) (hb : ∀ x, ‖φ x‖ ≤ B)
    (z : X) (v : E) :
    (∫ x, f x * ⟪φ (x + z) - φ x, v⟫ ∂μ) =
      ∫ x, ⟪φ x, (f (x - z) - f x) • v⟫ ∂μ := by
  have h₁ : Integrable (fun x => f x * ⟪φ (x + z), v⟫) μ := by
    apply hf.mul_bdd (c := B * ‖v‖)
      (((hφ.comp_measurable (measurable_id.add measurable_const)).inner
        stronglyMeasurable_const).aestronglyMeasurable)
    filter_upwards with x
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  have h₀ : Integrable (fun x => f x * ⟪φ x, v⟫) μ := by
    apply hf.mul_bdd (c := B * ‖v‖) (hφ.inner stronglyMeasurable_const).aestronglyMeasurable
    filter_upwards with x
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  simp only [inner_sub_left, mul_sub]
  rw [integral_sub h₁ h₀, ← integral_sub_right_eq_self (fun x => f x * ⟪φ (x + z), v⟫) z,
    ← integral_sub (h₁.comp_sub_right z) h₀]
  simp only [sub_add_cancel, real_inner_smul_right, sub_mul]

variable [SFinite μ] [SFinite ν] [MeasurableNeg X] [ν.IsNegInvariant] [CompleteSpace E]

/-- An exact integration-by-parts identity. The kernel need not be in L¹.
A common integrable majorant controls the trace of the test differences. -/
theorem parts {d : X → ℝ} (hf : Integrable f μ) (hφ : StronglyMeasurable φ)
    (hb : ∀ x, ‖φ x‖ ≤ B) (hk : StronglyMeasurable K) (hodd : ∀ z, K (-z) = -K z)
    (hd : Integrable d ν) (hdom : ∀ x z, ‖φ (x + z) - φ x‖ * ‖K z‖ ≤ d z)
    (h : Integrable (uncurry (slope K f)) (μ.prod ν)) :
    (∫ x, f x * divergence ν K φ x ∂μ) = -(∫ x, ⟪φ x, gradient ν K f x⟫ ∂μ) := by
  have hi := test_integrable hf hφ hk hd hdom
  have hj := paired_integrable hφ hb h
  have ha : (∫ x, ⟪φ x, gradient ν K f x⟫ ∂μ) =
      ∫ x, ∫ z, ⟪φ x, slope K f x z⟫ ∂ν ∂μ := by
    apply integral_congr_ae
    filter_upwards [h.prod_right_ae] with x hx
    exact (integral_inner hx (φ x)).symm
  rw [ha, integral_integral_swap hj,
    ← integral_neg_eq_self (fun z => ∫ x, ⟪φ x, slope K f x z⟫ ∂μ) ν, ← integral_neg]
  unfold divergence
  simp only [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with z
  unfold trace
  rw [shift hf hφ hb z (K z), ← integral_neg]
  simp only [slope, hodd, ← sub_eq_add_neg, smul_neg, inner_neg_right, neg_neg]

end Translation

section Norm

variable [SFinite μ] [SFinite ν]

omit [MeasurableAdd₂ X] [SFinite μ] in
theorem integrable_gradient (h : Integrable (uncurry (slope K f)) (μ.prod ν)) :
    Integrable (gradient ν K f) μ :=
  h.integral_prod_left

omit [MeasurableAdd₂ X] in
/-- L¹ variation of the gradient is bounded by the jump seminorm. -/
theorem gradient_bound (h : Integrable (uncurry (slope K f)) (μ.prod ν)) :
    (∫ x, ‖gradient ν K f x‖ ∂μ) ≤
      ∫ p : X × X, |f (p.1 + p.2) - f p.1| * ‖K p.2‖ ∂μ.prod ν := by
  calc
    _ ≤ ∫ x, ∫ z, ‖slope K f x z‖ ∂ν ∂μ := by
      apply integral_mono (integrable_gradient h).norm h.norm.integral_prod_left
      exact fun x => norm_integral_le_integral_norm _
    _ = ∫ p, ‖uncurry (slope K f) p‖ ∂μ.prod ν := (integral_prod _ h.norm).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      exact slope_norm K f p.1 p.2

end Norm

end NonLocalLib.Kernel.Translation
