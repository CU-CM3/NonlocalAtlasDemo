module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed perturbations of a symmetric interaction energy

The integral of the absolute kernel along each row and the absolute value
of the signed row integral enter separately. Cancellation in the second
quantity can make this bound sharper than estimating every jump in absolute
value. The measure may be continuous or atomic.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Kernel.KernelPerturbation

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- A bounds the unsigned row mass, G bounds the magnitude of its signed mass.
The rows must be integrable for the two bounds to have this interpretation. -/
structure Rows (μ : Measure X) (k : X → X → ℝ) (A G : ℝ) : Prop where
  measurable : Measurable (Function.uncurry k)
  symmetric : ∀ x y, k x y = k y x
  integrable : ∀ᵐ x ∂μ, Integrable (k x) μ
  unsigned : ∀ᵐ x ∂μ, (∫ y, |k x y| ∂μ) ≤ A
  signed : ∀ᵐ x ∂μ, |∫ y, k x y ∂μ| ≤ G

/-- The actual quadratic contribution of a symmetric perturbation. -/
def energy (μ : Measure X) (k : X → X → ℝ) (u : X → ℝ) : ℝ :=
  ∫ p, k p.1 p.2 * (u p.1 - u p.2) ^ 2 ∂(μ.prod μ)

variable {μ : Measure X} [SFinite μ] {k : X → X → ℝ} {A G : ℝ} {u : X → ℝ}

/-- The row estimate supplies both product-space integrability and a bound.
This prevents a nonintegrable product being silently assigned integral zero. -/
theorem Rows.weighted (hk : Rows μ k A G) (hu : Measurable u)
    (hu2 : Integrable (fun x => u x ^ 2) μ) :
    Integrable (fun p : X × X => |k p.1 p.2| * u p.1 ^ 2) (μ.prod μ) ∧
    (∫ p, |k p.1 p.2| * u p.1 ^ 2 ∂(μ.prod μ)) ≤ A * ∫ x, u x ^ 2 ∂μ := by
  let f := fun p : X × X => |k p.1 p.2| * u p.1 ^ 2
  have hf : StronglyMeasurable f :=
    (hk.measurable.norm.mul ((hu.comp measurable_fst).pow_const 2)).stronglyMeasurable
  have hm : StronglyMeasurable (Function.uncurry (fun x y => ‖f (x, y)‖)) := hf.norm
  have hb : ∀ᵐ x ∂μ, ‖∫ y, ‖f (x, y)‖ ∂μ‖ ≤ A * u x ^ 2 := by
    filter_upwards [hk.unsigned] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [f, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (u x))]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hi : Integrable f (μ.prod μ) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hk.integrable] with x hx
      exact hx.abs.mul_const (u x ^ 2)
    · exact (hu2.const_mul A).mono' hm.integral_prod_right.aestronglyMeasurable hb
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, ← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_left (hu2.const_mul A)
  filter_upwards [hk.unsigned] with x hx
  dsimp [f]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- A symmetric Schur bound for the mixed term in the quadratic energy. -/
theorem Rows.cross (hk : Rows μ k A G) (hu : Measurable u)
    (hu2 : Integrable (fun x => u x ^ 2) μ) :
    Integrable (fun p : X × X => k p.1 p.2 * (u p.1 * u p.2)) (μ.prod μ) ∧
    |∫ p, k p.1 p.2 * (u p.1 * u p.2) ∂(μ.prod μ)| ≤ A * ∫ x, u x ^ 2 ∂μ := by
  let f := fun p : X × X => |k p.1 p.2| * u p.1 ^ 2
  have h := hk.weighted hu hu2
  have hi : Integrable (fun p => (f p + f p.swap) / 2) (μ.prod μ) :=
    (h.1.add h.1.swap).div_const 2
  have hdom : ∀ᵐ p ∂(μ.prod μ),
      ‖k p.1 p.2 * (u p.1 * u p.2)‖ ≤ (f p + f p.swap) / 2 := by
    refine Filter.Eventually.of_forall ?_
    rintro ⟨x, y⟩
    dsimp [f]
    rw [hk.symmetric y x, abs_mul, abs_mul, ← mul_add, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hs := sq_nonneg (|u x| - |u y|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    linarith
  refine ⟨hi.mono' ?_ hdom, ?_⟩
  · exact (hk.measurable.mul ((hu.comp measurable_fst).mul
      (hu.comp measurable_snd))).aestronglyMeasurable
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi hdom).trans ?_
    have hf : Integrable f (μ.prod μ) := h.1
    have hf' : Integrable (fun p => f p.swap) (μ.prod μ) := hf.swap
    rw [integral_div, integral_add hf hf', integral_prod_swap f, add_self_div_two]
    exact h.2

/-- Absolute bound on the signed energy. The factor two corresponds to
integrating the squared jump on the full ordered product space. -/
theorem Rows.energy_estimate (hk : Rows μ k A G) (hu : Measurable u)
    (hu2 : Integrable (fun x => u x ^ 2) μ) :
    Integrable (fun p : X × X => k p.1 p.2 * (u p.1 - u p.2) ^ 2) (μ.prod μ) ∧
    |energy μ k u| ≤ 2 * (A + G) * ∫ x, u x ^ 2 ∂μ := by
  let f := fun p : X × X => k p.1 p.2 * u p.1 ^ 2
  let g := fun p : X × X => k p.1 p.2 * (u p.1 * u p.2)
  have hf : Integrable f (μ.prod μ) := by
    apply (hk.weighted hu hu2).1.mono'
      (hk.measurable.mul ((hu.comp measurable_fst).pow_const 2)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      change ‖k p.1 p.2 * u p.1 ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u p.1))]
  have hd : |∫ p, f p ∂(μ.prod μ)| ≤ G * ∫ x, u x ^ 2 ∂μ := by
    rw [integral_prod f hf, ← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hu2.const_mul G)
    filter_upwards [hk.signed] with x hx
    dsimp [f]
    rw [integral_mul_const, abs_mul, abs_of_nonneg (sq_nonneg (u x))]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  obtain ⟨hg, hx⟩ := hk.cross hu hu2
  have heq : (fun p : X × X => k p.1 p.2 * (u p.1 - u p.2) ^ 2) =
      fun p => f p + f p.swap - 2 * g p := by
    funext p
    dsimp [f, g]
    rw [hk.symmetric p.2 p.1]
    ring
  have hf' : Integrable (fun p => f p.swap) (μ.prod μ) := hf.swap
  have hsum : Integrable (fun p => f p + f p.swap) (μ.prod μ) := hf.add hf'
  have h2g : Integrable (fun p => 2 * g p) (μ.prod μ) := hg.const_mul 2
  constructor
  · rw [heq]
    exact hsum.sub h2g
  rw [energy, heq, integral_sub hsum h2g, integral_add hf hf',
    integral_prod_swap f, integral_const_mul]
  have hcross : |∫ p, g p ∂(μ.prod μ)| ≤ A * ∫ x, u x ^ 2 ∂μ := hx
  rw [abs_le] at hd hcross ⊢
  constructor <;> linarith

end NonLocalLib.Kernel.KernelPerturbation
