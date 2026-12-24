module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Localizing an ordered-pair weak test

Measures μ and ν describe the interior and exterior, e.g. the restrictions
to a measurable set and its complement. On a crossing pair the two orders
of testing combine. The kernel need not be symmetric.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TestSplit
open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [SFinite μ] [SFinite ν]

def test (k a : X → X → ℝ) (v : X → ℝ) (z : X × X) :=
  k z.1 z.2 * a z.1 z.2 * (v z.1 - v z.2)

def crossing (k a : X → X → ℝ) (v : X → ℝ) (z : X × X) :=
  (k z.1 z.2 + k z.2 z.1) * a z.1 z.2 * v z.1

variable {k a : X → X → ℝ} {v : X → ℝ}

theorem parts (skew : ∀ x y, a y x = -a x y) (outside : ∀ᵐ y ∂ν, v y = 0)
    (int : Integrable (test k a v) ((μ + ν).prod (μ + ν))) :
    Integrable (test k a v) (μ.prod μ) ∧ Integrable (crossing k a v) (μ.prod ν) ∧
      (∫ z, test k a v z ∂(μ + ν).prod (μ + ν)) =
        (∫ z, test k a v z ∂μ.prod μ) + ∫ z, crossing k a v z ∂μ.prod ν := by
  let f := test k a v
  have hx : (fun z => f z + f z.swap) =ᵐ[μ.prod ν] crossing k a v := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae outside] with z hz
    change v z.2 = 0 at hz
    simp only [f,test,crossing,Prod.fst_swap,Prod.snd_swap,hz]
    rw [skew z.1 z.2]
    ring
  have ho : f =ᵐ[ν.prod ν] 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae outside,
      Measure.quasiMeasurePreserving_snd.ae outside] with z hz hw
    change v z.1 = 0 at hz
    change v z.2 = 0 at hw
    simp [f,test,hz,hw]
  simp only [Measure.add_prod, Measure.prod_add, integrable_add_measure] at int
  obtain ⟨⟨h1,h3⟩,⟨h2,h4⟩⟩ := int
  have flip : Integrable (fun z => f z.swap) (μ.prod ν) := h3.swap
  refine ⟨h1,(h2.add flip).congr hx,?_⟩
  have h0 : (∫ z, f z ∂ν.prod ν) = 0 := by rw [integral_congr_ae ho]; simp
  rw [Measure.add_prod,Measure.prod_add,Measure.prod_add,
    integral_add_measure (h1.add_measure h2) (h3.add_measure h4),
    integral_add_measure h1 h2, integral_add_measure h3 h4, ← integral_congr_ae hx,
    integral_add h2 flip, integral_prod_swap f]
  change _ + ((∫ z, f z ∂ν.prod μ) + ∫ z, f z ∂ν.prod ν) = _
  rw [h0, add_zero, add_assoc]

/-- Convert a tail bound on the test support to an estimate of the
exterior weighted integral. No bound is imposed on zero-test rows. -/
theorem rows {w : X → X → ℝ} {B : ℝ}
    (pos : ∀ x, 0 ≤ v x) (hv : Integrable v μ)
    (hi : Integrable (fun z : X × X => w z.1 z.2 * v z.1) (μ.prod ν))
    (bound : ∀ᵐ x ∂μ, v x ≠ 0 → (∫ y, w x y ∂ν) ≤ B) :
    (∫ z : X × X, w z.1 z.2 * v z.1 ∂μ.prod ν) ≤ B * ∫ x, v x ∂μ := by
  rw [integral_prod _ hi, ← integral_const_mul]
  refine integral_mono_ae hi.integral_prod_left (hv.const_mul B) ?_
  filter_upwards [bound] with x hx
  change (∫ y, w x y * v x ∂ν) ≤ B * v x
  rw [integral_mul_const]
  by_cases h : v x = 0
  · rw [h,mul_zero,mul_zero]
  · exact mul_le_mul_of_nonneg_right (hx h) (pos x)

end NonLocalLib.Kernel.TestSplit
