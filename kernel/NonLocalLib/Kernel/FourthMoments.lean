module

public import NonLocalLib.Kernel.Isotropic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fourth angular moments of normalized radial kernels

The quotient by the squared radius leaves only the finite second
moment as an integrability requirement. In particular this argument
does not require a finite mass at the origin.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Isotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ}

/-- Four linear probes with radial normalization. -/
def four (k : ℝ → ℝ) (a b c d z : E) : ℝ :=
  k ‖z‖ / ‖z‖ ^ 2 * (⟪a,z⟫ * ⟪b,z⟫ * ⟪c,z⟫ * ⟪d,z⟫)

theorem Profile.integrable_four (p : Profile E k) (a b c d : E) :
    Integrable (four k a b c d) := by
  apply (p.finite.const_mul (‖a‖ * ‖b‖ * ‖c‖ * ‖d‖)).mono'
  · have hm := p.measurable
    unfold four
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  filter_upwards with z
  by_cases hz : z = 0
  · simp [four, hz]
  have h : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have pos := p.nonneg _ h.le
  rw [Real.norm_eq_abs, four, abs_mul, abs_of_nonneg (div_nonneg pos (sq_nonneg _)),
    abs_mul, abs_mul, abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (mul_le_mul (abs_real_inner_le_norm a z)
      (abs_real_inner_le_norm b z) (abs_nonneg _) (by positivity))
      (abs_real_inner_le_norm c z) (abs_nonneg _) (by positivity))
      (abs_real_inner_le_norm d z) (abs_nonneg _) (by positivity))
    (div_nonneg pos (sq_nonneg _)))
  exact le_of_eq (by field_simp)

theorem fourth_rotation (k : ℝ → ℝ) {u v : E} (h : ‖u‖ = ‖v‖) :
    (∫ z, four k u u u u z) = ∫ z, four k v v v v z := by
  let R := (ℝ ∙ (u - v))ᗮ.reflection
  have exchange : R u = v := Submodule.reflection_sub h
  have change := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (four k v v v v)
  simpa only [four, ← exchange, R.norm_map, R.inner_map_map] using change

theorem fourth_radial (k : ℝ → ℝ) {e : E} (he : ‖e‖ = 1) (u : E) :
    (∫ z, four k u u u u z) = ‖u‖ ^ 4 * ∫ z, four k e e e e z := by
  have h : ‖u‖ = ‖‖u‖ • e‖ := by simp [norm_smul, he]
  rw [fourth_rotation k h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [four, real_inner_smul_left]
  ring

theorem Profile.four_pair (p : Profile E k) {e : E} (he : ‖e‖ = 1) (u v : E) :
    (∫ z, four k u u v v z) =
      (∫ z, four k e e e e z) / 3 * (‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * ⟪u,v⟫ ^ 2) := by
  have h : (∫ z, four k (u+v) (u+v) (u+v) (u+v) z) +
      (∫ z, four k (u-v) (u-v) (u-v) (u-v) z) =
      2 * (∫ z, four k u u u u z) + 2 * (∫ z, four k v v v v z) +
        12 * (∫ z, four k u u v v z) := by
    rw [← integral_add (p.integrable_four ..) (p.integrable_four ..),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((p.integrable_four ..).const_mul _) ((p.integrable_four ..).const_mul _)]
    have hi : Integrable (fun z => (2:ℝ) * four k u u u u z + 2 * four k v v v v z) :=
      ((p.integrable_four ..).const_mul (2:ℝ)).add ((p.integrable_four ..).const_mul (2:ℝ))
    erw [← integral_add hi ((p.integrable_four u u v v).const_mul (12:ℝ))]
    apply integral_congr_ae
    filter_upwards with z
    simp only [four, inner_add_left, inner_sub_left]
    ring
  rw [fourth_radial k he (u+v), fourth_radial k he (u-v), fourth_radial k he u,
    fourth_radial k he v, show ‖u+v‖^4 = (‖u+v‖^2)^2 by ring,
    show ‖u-v‖^4 = (‖u-v‖^2)^2 by ring, norm_add_sq_real, norm_sub_sq_real] at h
  linarith only [h]

theorem Profile.fourth_self (p : Profile E k) {e : E} (he : ‖e‖ = 1) :
    (∫ z, four k e e e e z) = 3 / (finrank ℝ E + 2 : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  let m := ∫ z, four k e e e e z
  have split (z : E) : ∑ i, four k e e (b i) (b i) z = k ‖z‖ * ⟪e,z⟫ ^ 2 := by
    simp_rw [four, show ∀ x : E, ⟪e,z⟫ * ⟪e,z⟫ * ⟪x,z⟫ * ⟪x,z⟫ =
      ⟪e,z⟫ ^ 2 * ⟪x,z⟫ ^ 2 from fun _ => by ring]
    rw [← Finset.mul_sum, ← Finset.mul_sum, b.sum_sq_inner_right]
    by_cases hz : z = 0
    · simp [hz]
    have h := norm_ne_zero_iff.mpr hz
    field_simp
  have H : (1:ℝ) = m / 3 * (finrank ℝ E + 2 : ℝ) := by
    calc
      _ = ∫ z : E, k ‖z‖ * ⟪e,z⟫ ^ 2 := (p.diagonal e he).symm
      _ = ∑ i, ∫ z : E, four k e e (b i) (b i) z := by
        rw [← integral_finsetSum _ (fun i _ => p.integrable_four e e (b i) (b i))]
        simp_rw [split]
      _ = _ := by
        have aux (i : Fin (finrank ℝ E)) := p.four_pair he e (b i)
        simp_rw [aux, he, b.orthonormal.1, one_pow, one_mul,
          ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          b.sum_sq_inner_left, he]
        simp [m]
  apply (eq_div_iff (by positivity : (finrank ℝ E : ℝ) + 2 ≠ 0)).mpr
  change m * _ = _
  linarith only [H]

theorem Profile.four_two (p : Profile E k) (u v : E) :
    (∫ z, four k u u v v z) * (finrank ℝ E + 2 : ℝ) =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * ⟪u,v⟫ ^ 2 := by
  by_cases h : u = 0
  · simp [h, four]
  have hu : ‖‖u‖⁻¹ • u‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr h]
  rw [p.four_pair hu, p.fourth_self hu]
  have hd : (finrank ℝ E + 2 : ℝ) ≠ 0 := by positivity
  field_simp

theorem Profile.four_twice (p : Profile E k) (u a b : E) :
    (∫ z, four k u u a b z) * (finrank ℝ E + 2 : ℝ) =
      ‖u‖ ^ 2 * ⟪a,b⟫ + 2 * ⟪u,a⟫ * ⟪u,b⟫ := by
  have h : (∫ z, four k u u (a+b) (a+b) z) - (∫ z, four k u u (a-b) (a-b) z) =
      4 * ∫ z, four k u u a b z := by
    rw [← integral_sub (p.integrable_four ..) (p.integrable_four ..), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [four, inner_add_left, inner_sub_left]
    ring
  have q := congrArg (fun t => t * (finrank ℝ E + 2 : ℝ)) h
  rw [sub_mul, p.four_two, p.four_two, norm_add_sq_real, norm_sub_sq_real,
    inner_add_right, inner_sub_right] at q
  linarith only [q]

/-- Isotropic fourth moment in arbitrary dimension. The coefficient
is fixed by the second moment being the dimension. -/
theorem Profile.fourth (p : Profile E k) (u v a b : E) :
    (∫ z, four k u v a b z) * (finrank ℝ E + 2 : ℝ) =
      ⟪u,v⟫ * ⟪a,b⟫ + ⟪u,a⟫ * ⟪v,b⟫ + ⟪v,a⟫ * ⟪u,b⟫ := by
  have h : (∫ z, four k (u+v) (u+v) a b z) - (∫ z, four k (u-v) (u-v) a b z) =
      4 * ∫ z, four k u v a b z := by
    rw [← integral_sub (p.integrable_four ..) (p.integrable_four ..), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [four, inner_add_left, inner_sub_left]
    ring
  have q := congrArg (fun t => t * (finrank ℝ E + 2 : ℝ)) h
  rw [sub_mul, p.four_twice, p.four_twice, norm_add_sq_real, norm_sub_sq_real] at q
  simp only [inner_add_left, inner_sub_left] at q
  linarith only [q]

end NonLocalLib.Kernel.Isotropic
