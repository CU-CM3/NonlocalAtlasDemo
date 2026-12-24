module

public import NonLocalLib.Application.S12InterpolationMeasures
public import NonLocalLib.Application.N2Stress
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Exact moments on a physical horizon

Pull back through the volume-preserving Euclidean coordinates and
rescale each homogeneous degree-two test. This lets the stress
calculation for N2 work with the open physical ball and coordinate
density in S12, without requiring a finite zeroth moment.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set MeasureTheory Module NonLocalLib.Kernel.Isotropic
open scoped NNReal RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {δ : ℝ} {ρ : ℝ → ℝ≥0}

local notation "E" => EuclideanSpace ℝ ι
local notation "b" => EuclideanSpace.basisFun ι ℝ

def scaledDensity (ι : Type*) [Fintype ι] (δ : ℝ) (ρ : ℝ → ℝ≥0) (t : ℝ) :=
  δ ^ (Fintype.card ι + 2) * (if δ * t < δ then (ρ (δ * t) : ℝ) else 0)

theorem length_coord (z : E) : lengthSq z.ofLp = ‖z‖ ^ 2 := by
  simp [lengthSq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem scaled_test (hd : 0 < δ) (hρ : Measurable ρ) (f : ScalarMap ι)
    (hom : ∀ s, f (δ • s) = δ^2 * f s) :
    (∫ s, f s ∂continuum ι δ ρ) =
    ∫ z : E, scaledDensity ι δ ρ ‖z‖ * f z.ofLp := by
  let G (s : ι → ℝ) := (horizon ι δ).indicator
    (fun t => (ρ (Real.sqrt (lengthSq t)) : ℝ) * f t) s
  have m : MeasurableSet (horizon ι δ) := by
    unfold horizon lengthSq
    exact measurableSet_lt (by fun_prop) measurable_const
  rw [radial_formula hρ, ← integral_indicator m]
  change (∫ s, G s) = _
  let H (z : E) := G z.ofLp
  have shift : (∫ z, H z) = ∫ s, G s :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding G
  rw [← shift]
  have inv := Measure.integral_comp_smul_of_nonneg volume H δ (hR := hd.le)
  rw [smul_eq_mul, finrank_euclideanSpace] at inv
  calc
    _ = δ ^ Fintype.card ι * ∫ z, H (δ • z) := by rw [inv, mul_inv_cancel_left₀ (by positivity)]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [H, G, Set.indicator, horizon, mem_ofPred_eq, length_coord,
        Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_pos hd,
        show (δ • z).ofLp = δ • z.ofLp from rfl, hom, scaledDensity, pow_add]
      split <;> ring

variable [Nonempty ι]

theorem continuum_profile (hd : 0 < δ) (hρ : Measurable ρ)
    (eq : (∫ s in horizon ι δ, (ρ (Real.sqrt (lengthSq s)) : ℝ)*lengthSq s) = dim ι) :
    Profile E (scaledDensity ι δ ρ) := by
  have scale (s : ι → ℝ) : lengthSq (δ • s) = δ^2 * lengthSq s := by
    simp [lengthSq, mul_pow, Finset.mul_sum]
  have normed := (scaled_test hd hρ lengthSq scale).symm.trans ((radial_formula hρ _ _).trans eq)
  simp_rw [length_coord] at normed
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold scaledDensity
    apply measurable_const.mul
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      ((hρ.comp (measurable_const.mul measurable_id)).coe_nnreal_real) measurable_const
  · intro t _
    unfold scaledDensity
    split <;> positivity
  · intro t ht
    simp [scaledDensity, not_lt.mpr (le_mul_of_one_le_right hd.le ht.le)]
  · by_contra h
    rw [integral_undef h] at normed
    exact (show 0 < dim ι by unfold dim; positivity).ne normed
  · simpa only [finrank_euclideanSpace, dim] using normed

variable [DecidableEq ι]

theorem continuum_second (hd : 0 < δ) (hρ : Measurable ρ)
    (eq : (∫ s in horizon ι δ, (ρ (Real.sqrt (lengthSq s)) : ℝ)*lengthSq s) = dim ι)
    (i j : ι) :
    (∫ s, s i*s j ∂continuum ι δ ρ) = if i=j then (1:ℝ) else 0 := by
  rw [scaled_test hd hρ _ (by intro s; simp; ring)]
  have main := N2.Elastic.second (continuum_profile hd hρ eq) (b i) (b j)
  have test (l : ι) (z : E) : ⟪b l,z⟫ = z.ofLp l := by
    rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  rw [orthonormal_iff_ite.mp (b).orthonormal] at main
  simpa only [test] using main

theorem continuum_fourth (hd : 0 < δ) (hρ : Measurable ρ)
    (eq : (∫ s in horizon ι δ, (ρ (Real.sqrt (lengthSq s)) : ℝ)*lengthSq s) = dim ι)
    (i j k l : ι) :
    (∫ s, (s i*s j/lengthSq s)*(s k*s l) ∂continuum ι δ ρ) =
    ((if i=j then 1 else 0) * (if k=l then 1 else 0) +
     (if i=k then 1 else 0) * (if j=l then 1 else 0) +
     (if i=l then 1 else 0) * (if j=k then 1 else 0)) / (dim ι+2) := by
  have scale (s : ι → ℝ) : lengthSq (δ • s) = δ^2 * lengthSq s := by
    simp [lengthSq, mul_pow, Finset.mul_sum]
  rw [scaled_test hd hρ _ (by
    intro s
    simp only [scale, Pi.smul_apply, smul_eq_mul]
    rw [show δ * s i * (δ * s j) = δ ^ 2 * (s i * s j) by ring,
      mul_div_mul_left _ _ (by positivity : δ^2 ≠ 0)]
    ring)]
  have test (a : ι) (z : E) : ⟪b a,z⟫ = z.ofLp a := by
    rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  have main := (continuum_profile hd hρ eq).fourth (b i) (b j) (b k) (b l)
  simp only [orthonormal_iff_ite.mp (b).orthonormal, finrank_euclideanSpace] at main
  unfold dim
  rw [eq_div_iff (by positivity)]
  rw [mul_comm (if i=l then (1:ℝ) else 0), ← main]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [NonLocalLib.Kernel.Isotropic.four, test, length_coord, div_eq_mul_inv]
  ring

#print axioms continuum_second
#print axioms continuum_fourth

end NonLocalLib.Application.S12.Interpolation
