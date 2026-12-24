module

public import NonLocalLib.Kernel.Directional
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isotropic second moments in a finite-dimensional Euclidean space

Reflections exchange any two unit directions. Comparing the directions
u+v and u-v then kills mixed moments along orthogonal axes. Thus one
scalar moment determines the entire quadratic action of a radial kernel.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Laplacian NonLocalLib.Kernel.Directional
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Isotropic

/-- A nonnegative unit-radius profile with finite normalized second moment.
Its total mass and first moment may diverge. -/
structure Profile (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℝ → ℝ) : Prop where
  measurable : Measurable k
  nonneg : ∀ r, 0 ≤ r → 0 ≤ k r
  cutoff : ∀ r, 1 < r → k r = 0
  finite : Integrable (fun z : E => k ‖z‖ * ‖z‖ ^ 2)
  normalized : (∫ z : E, k ‖z‖ * ‖z‖ ^ 2) = finrank ℝ E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ}

/-- The variance of a linear probe is unchanged under rotations and reflections. -/
theorem variance (k : ℝ → ℝ) {u v : E} (equal : ‖u‖ = ‖v‖) :
    (∫ z : E, k ‖z‖ * ⟪u, z⟫ ^ 2) = ∫ z : E, k ‖z‖ * ⟪v, z⟫ ^ 2 := by
  let R := (ℝ ∙ (u - v))ᗮ.reflection
  have exchange : R u = v := Submodule.reflection_sub equal
  have change := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun z => k ‖z‖ * ⟪v, z⟫ ^ 2)
  simpa only [← exchange, R.norm_map, R.inner_map_map] using change

theorem Profile.product (h : Profile E k) (u v : E) :
    Integrable (fun z => k ‖z‖ * (⟪u, z⟫ * ⟪v, z⟫)) := by
  have meas := h.measurable.comp (measurable_norm (α := E))
  apply (h.finite.const_mul (‖u‖ * ‖v‖)).mono'
    ((meas.mul (show Measurable (fun z => ⟪u, z⟫ * ⟪v, z⟫) by fun_prop)).aestronglyMeasurable)
  filter_upwards with z
  have pos := h.nonneg _ (norm_nonneg z)
  change ‖k ‖z‖ * (⟪u, z⟫ * ⟪v, z⟫)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg pos]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (abs_real_inner_le_norm u z) (abs_real_inner_le_norm v z)
      (abs_nonneg _) (by positivity)) pos)
  exact le_of_eq (by ring)

theorem Profile.square (h : Profile E k) (u : E) :
    Integrable (fun z => k ‖z‖ * ⟪u, z⟫ ^ 2) := by
  simpa only [sq] using h.product u u

theorem Profile.diagonal (h : Profile E k) (u : E) (hu : ‖u‖ = 1) :
    (∫ z : E, k ‖z‖ * ⟪u, z⟫ ^ 2) = 1 := by
  let b := stdOrthonormalBasis ℝ E
  have nonzero : Nontrivial E := ⟨u, 0, norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)⟩
  have positive : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ))
  apply mul_left_cancel₀ positive.ne'
  calc
    _ = ∑ _i : Fin (finrank ℝ E), ∫ z : E, k ‖z‖ * ⟪u, z⟫ ^ 2 := by simp
    _ = ∑ i, ∫ z : E, k ‖z‖ * ⟪b i, z⟫ ^ 2 := by
      exact Finset.sum_congr rfl fun i _ => variance k (hu.trans (b.orthonormal.1 i).symm)
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => h.square (b i))]
      simp_rw [← Finset.mul_sum, b.sum_sq_inner_right]
      rw [h.normalized, mul_one]

theorem Profile.cross (h : Profile E k) {u v : E} (orth : ⟪u, v⟫ = 0) :
    (∫ z : E, k ‖z‖ * (⟪u, z⟫ * ⟪v, z⟫)) = 0 := by
  have equal : ‖u + v‖ = ‖u - v‖ := by
    rw [show ‖u + v‖ = Real.sqrt (‖u + v‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm,
      show ‖u - v‖ = Real.sqrt (‖u - v‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm,
      norm_add_sq_real, norm_sub_sq_real, orth]
    simp
  have eq := sub_eq_zero.mpr (variance k equal)
  rw [← integral_sub (h.square _) (h.square _)] at eq
  have ident (z : E) : k ‖z‖ * ⟪u + v, z⟫ ^ 2 - k ‖z‖ * ⟪u - v, z⟫ ^ 2 =
      4 * (k ‖z‖ * (⟪u, z⟫ * ⟪v, z⟫)) := by
    rw [inner_add_left, inner_sub_left]
    ring
  simp_rw [ident, integral_const_mul] at eq
  linarith only [eq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem expand {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (D : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (z : E) :
    D z z = ∑ i, ∑ j, (⟪b i, z⟫ * ⟪b j, z⟫) * D (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr' z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Profile.trace (h : Profile E k) (v : E → ℝ) (x : E) :
    (∫ z : E, k ‖z‖ * quad v x z) = Δ v x := by
  let b := stdOrthonormalBasis ℝ E
  let D := (fderiv ℝ (fderiv ℝ v) x).toLinearMap₁₂
  let F (i j : Fin (finrank ℝ E)) (z : E) := k ‖z‖ * (⟪b i, z⟫ * ⟪b j, z⟫) * D (b i) (b j)
  have integr (i j) : Integrable (F i j) := (h.product _ _).mul_const _
  have split (z : E) : k ‖z‖ * quad v x z = ∑ i, ∑ j, F i j z := by
    rw [quad, iteratedFDeriv_two_apply]
    change k ‖z‖ * D z z = _
    rw [expand b D z]
    simp only [Finset.mul_sum, F, mul_assoc]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
  simp_rw [split]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integr i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => integr i j), Finset.sum_eq_single i]
  · unfold F
    rw [integral_mul_const]
    simp_rw [← sq, h.diagonal (b i) (b.orthonormal.1 i), one_mul, iteratedFDeriv_two_apply]
    rfl
  · intro j _ hji
    unfold F
    rw [integral_mul_const, h.cross (b.orthonormal.inner_eq_zero hji.symm), zero_mul]
  · simp

end NonLocalLib.Kernel.Isotropic
