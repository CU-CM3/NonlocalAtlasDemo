module

public import NonLocalLib.Kernel.BondForm
public import NonLocalLib.Kernel.BondWeak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Hilbert representation of a nonlocal bond form

Use displacement and base point as independent variables. The gradient
is the restricted increment multiplied by the square root of the weight.
Thus a function has finite energy exactly when its gradient is in L².
The physical two-point bilinear form is the inner product there.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set Filter
open scoped Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.BondScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} {u v : E → ℝ} {k : ℝ → ℝ} {δ : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)

def gradient (S : Set E) (k : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) (p : E × E) :=
  Real.sqrt (scaled (finrank ℝ E) k δ ‖p.1‖) * increment S u p.1 p.2

def bilinear (S : Set E) (k : ℝ → ℝ) (δ : ℝ) (u v : E → ℝ) :=
  ∫ x in S, ∫ y in S, scaled (finrank ℝ E) k δ ‖y - x‖ * ((u y - u x) * (v y - v x))

theorem diagonal (S : Set E) (k : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) :
    bilinear S k δ u u = form S S u k δ := by
  simp only [bilinear, form, scaled, sq]

theorem scaled_pos (p : Isotropic.Profile E k) (h : 0 < δ) (z : E) :
    0 ≤ scaled (finrank ℝ E) k δ ‖z‖ :=
  div_nonneg (p.nonneg _ (div_nonneg (norm_nonneg _) h.le)) (by positivity)

theorem gradient_meas (s : MeasurableSet S) (p : Isotropic.Profile E k) (hu : Square u)
    (δ : ℝ) : Measurable (gradient S k δ u) := by
  have w : Measurable (fun z : E × E => scaled (finrank ℝ E) k δ ‖z.1‖) :=
    (p.measurable.comp (measurable_fst.norm.div_const δ)).div_const _
  exact w.sqrt.mul (hu.meas s)

theorem gradient_sq (p : Isotropic.Profile E k) (h : 0 < δ) (S : Set E)
    (u : E → ℝ) (z x : E) : gradient S k δ u (z, x) ^ 2 =
    scaled (finrank ℝ E) k δ ‖z‖ * increment S u z x ^ 2 := by
  rw [gradient, mul_pow, Real.sq_sqrt (scaled_pos p h z)]

theorem finite_iff_gradient (s : MeasurableSet S) (p : Isotropic.Profile E k)
    (h : 0 < δ) (hu : Square u) :
    FiniteEnergy S u k δ ↔ MemLp (gradient S k δ u) 2 ν := by
  have m := gradient_meas s p hu δ
  have r (z : E) : (∫ x, ‖gradient S k δ u (z, x) ^ 2‖) =
      scaled (finrank ℝ E) k δ ‖z‖ * shift S u z := by
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), gradient_sq p h]
    rw [integral_const_mul, shift]
  rw [memLp_two_iff_integrable_sq m.aestronglyMeasurable, integrable_prod_iff
    (m.pow_const (2 : ℕ)).aestronglyMeasurable]
  simp_rw [r]
  refine ⟨fun hi => ⟨?_, hi⟩, fun hi => hi.2⟩
  filter_upwards with z
  simp_rw [gradient_sq p h]
  exact (hu.integrable s z).const_mul _

theorem gradient_product (p : Isotropic.Profile E k) (h : 0 < δ) (S : Set E)
    (u v : E → ℝ) (z x : E) : gradient S k δ u (z, x) * gradient S k δ v (z, x) =
    scaled (finrank ℝ E) k δ ‖z‖ * (increment S u z x * increment S v z x) := by
  rw [gradient, gradient, mul_mul_mul_comm, ← sq, Real.sq_sqrt (scaled_pos p h z)]

theorem bilinear_integral (s : MeasurableSet S) (p : Isotropic.Profile E k)
    (h : 0 < δ) (hu : Square u) (hv : Square v)
    (fu : FiniteEnergy S u k δ) (fv : FiniteEnergy S v k δ) :
    bilinear S k δ u v = ∫ a, gradient S k δ u a * gradient S k δ v a ∂ν := by
  have prod : Integrable (fun a => gradient S k δ u a * gradient S k δ v a) ν :=
    ((finite_iff_gradient s p h hu).mp fu).integrable_mul ((finite_iff_gradient s p h hv).mp fv)
  rw [integral_prod _ prod, integral_integral_swap prod, bilinear, ← integral_indicator s]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [gradient_product p h]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, ← integral_indicator s]
    conv_lhs => rw [← integral_add_left_eq_self _ x]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : x + z ∈ S <;> simp [increment, hx, hz]
  · simp [increment, hx]

theorem bilinear_shift (s : MeasurableSet S) (p : Isotropic.Profile E k)
    (h : 0 < δ) (hu : Square u) (hv : Square v)
    (fu : FiniteEnergy S u k δ) (fv : FiniteEnergy S v k δ) :
    bilinear S k δ u v = ∫ z, scaled (finrank ℝ E) k δ ‖z‖ *
      ∫ x, increment S u z x * increment S v z x := by
  have prod : Integrable (fun a => gradient S k δ u a * gradient S k δ v a) ν :=
    ((finite_iff_gradient s p h hu).mp fu).integrable_mul ((finite_iff_gradient s p h hv).mp fv)
  rw [bilinear_integral s p h hu hv fu fv, integral_prod _ prod]
  simp_rw [gradient_product p h, integral_const_mul]

theorem bilinear_inner (s : MeasurableSet S) (p : Isotropic.Profile E k)
    (h : 0 < δ) (hu : Square u) (hv : Square v)
    (fu : FiniteEnergy S u k δ) (fv : FiniteEnergy S v k δ) :
    bilinear S k δ u v = ⟪((finite_iff_gradient s p h hu).mp fu).toLp _,
      ((finite_iff_gradient s p h hv).mp fv).toLp _⟫ := by
  rw [bilinear_integral s p h hu hv fu fv, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [((finite_iff_gradient s p h hu).mp fu).coeFn_toLp,
    ((finite_iff_gradient s p h hv).mp fv).coeFn_toLp] with x a b
  rw [a, b, Real.inner_apply, mul_comm]

end NonLocalLib.Kernel.BondScale
