module

public import Applications.N5Refinement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A nonvanishing consistency defect on the six-node family

This separate test uses a fixed smooth polynomial, a radial kernel
Kδ = 1/δ inside the disk and the scalar factor δ^(-3). Thus the
kernel is bounded by 1/r on the punctured disk and the reproduction
order 2 is strictly larger than the envelope exponent 1. The estimates
and geometry apply to one neighborhood. No global mesh, vector
elasticity system or claim about a published experiment is inferred.
-/

@[expose] public section
noncomputable section
namespace Applications.N5RefinementLimit
open Metric Filter Topology Matrix MeasureTheory NonlocalKernel.MinimumNorm
  NonlocalKernel.Quadrature Applications.N5Refinement
open scoped Pointwise ContDiff

def oddTerm (z : ℂ) : ℝ := z.re * z.im ^ 2
def profile (z : ℂ) : ℝ := oddTerm z - z.re ^ 2
def integrand (δ : ℝ) (z : ℂ) : ℝ := 1/δ * (profile 0 - profile z)

def continuum (δ : ℝ) : ℝ :=
  (δ ^ 3)⁻¹ * ∫ z in ball (0:ℂ) δ, integrand δ z

def discrete (δ : ℝ) : ℝ :=
  (δ ^ 3)⁻¹ * eval Finset.univ (physical δ) (integrand δ ∘ nodes δ)

def defect : ℝ := data 3/4 - N5.mass/1024
def slope : ℝ := N5.mass/64 - data 5/16

theorem smooth : ContDiff ℝ ∞ profile :=
  (Complex.reCLM.contDiff.mul (Complex.imCLM.contDiff.pow 2)).sub (Complex.reCLM.contDiff.pow 2)

theorem envelope {δ : ℝ} (hd : 0 < δ) {z : ℂ} (hz : z ∈ ball (0:ℂ) δ) (hne : z ≠ 0) :
    |1 / δ| ≤ 1 / ‖z‖ := by
  rw [abs_of_pos (one_div_pos.mpr hd)]
  exact one_div_le_one_div_of_le (norm_pos_iff.mpr hne) (mem_ball_zero_iff.mp hz).le

theorem constant_moment : data 0 = N5.mass := by
  change (∫ z in N5.disk, (1:ℝ)) = _
  rw [setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem first_moment : data 1 = 0 :=
  N5.odd_integral Complex.re fun _ => Complex.neg_re _

theorem second_moment : data 3 = ∫ z in N5.disk, N5.test z := rfl

/-- The subdisk centered at 3/4 of radius 1/4 has one sixteenth of
the mass, and every real coordinate on it exceeds 1/2. -/
theorem lower_moment : N5.mass / 64 ≤ data 3 := by
  let c : ℂ := ((3/4:ℝ) : ℂ)
  let D := ball c (1/4)
  have hsub : D ⊆ N5.disk := ball_subset_ball' (by norm_num [c])
  have hm : volume.real D = N5.mass / 16 := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ c (by norm_num : (0:ℝ) < 1/4),
      Complex.finrank_real_complex, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]
    unfold N5.mass N5.disk
    rw [measureReal_def]
    ring
  have ht : IntegrableOn N5.test N5.disk volume :=
    N5.integrable_disk (Complex.continuous_re.pow 2)
  have hy (z : ℂ) (hz : z ∈ D) : (1:ℝ)/4 ≤ N5.test z := by
    have hh := mem_ball.mp hz
    rw [dist_eq_norm] at hh
    have hu := (Complex.abs_re_le_norm (z-c)).trans_lt hh
    rw [Complex.sub_re, abs_lt] at hu
    simp only [c, Complex.ofReal_re] at hu
    unfold N5.test
    nlinarith [hu.1]
  rw [second_moment]
  calc
    _ = ∫ _z in D, (1:ℝ)/4 := by
      rw [setIntegral_const, smul_eq_mul, hm]
      ring
    _ ≤ ∫ z in D, N5.test z := setIntegral_mono_on
      (integrableOn_const measure_ball_lt_top.ne) (ht.mono_set hsub) measurableSet_ball hy
    _ ≤ _ := setIntegral_mono_set ht (Eventually.of_forall fun z => sq_nonneg z.re)
      (Eventually.of_forall fun _ h => hsub h)

theorem defect_positive : 0 < defect := by
  unfold defect
  linarith [N5.mass_pos, lower_moment]

theorem continuum_value {δ : ℝ} (hd : 0 < δ) : continuum δ = data 3 := by
  have hodd := N5.odd_integral oddTerm (by
    intro z
    simp [oddTerm])
  have he (z : ℂ) : integrand δ (δ • z) = δ * N5.test z - δ^2 * oddTerm z := by
    simp only [integrand, profile, oddTerm, N5.test, Complex.zero_re, Complex.zero_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    field_simp
    ring
  have hi := Measure.setIntegral_comp_smul (volume : Measure ℂ) (integrand δ)
    N5.disk hd.ne'
  have ht : IntegrableOn N5.test N5.disk volume :=
    N5.integrable_disk (Complex.continuous_re.pow 2)
  have ho : IntegrableOn oddTerm N5.disk volume :=
    N5.integrable_disk (Complex.continuous_re.mul (Complex.continuous_im.pow 2))
  simp_rw [he] at hi
  rw [integral_sub (ht.const_mul _) (ho.const_mul _), integral_const_mul,
    integral_const_mul, hodd, mul_zero, sub_zero, ← second_moment,
    show δ • N5.disk = ball (0:ℂ) δ from smul_unitBall_of_pos hd,
    Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul] at hi
  unfold continuum
  field_simp at hi ⊢
  linarith

/-- At the nodes, δ times a cubic agrees with a quadratic. Its
coefficients are computed before applying the exactness theorem. -/
def coefficients (δ : ℝ) : J → ℝ :=
  ![δ/64 - 1/1024, -δ/4, 0, 1+1/4, 0, -δ/16]

theorem identity (δ : ℝ) (j : J) :
    ((design δ)ᵀ *ᵥ coefficients δ) j =
      (relative δ j).re ^ 2 - δ * oddTerm (relative δ j) := by
  rw [synthesis]
  fin_cases j <;> norm_num [coefficients, relative, oddTerm] <;> ring

theorem discrete_value {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/32) :
    discrete δ = data 3 + defect + δ * slope := by
  have hf : design δ *ᵥ fitted δ = data := (isMinimum_weights (independent hd hs) _).1
  calc
    _ = eval Finset.univ (fitted δ) ((design δ)ᵀ *ᵥ coefficients δ) := by
      rw [discrete, eval, eval, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [identity]
      simp only [physical, Pi.smul_apply, smul_eq_mul, Function.comp_apply, integrand, nodes,
        profile, oddTerm, Complex.zero_re, Complex.zero_im, Complex.smul_re, Complex.smul_im]
      field_simp
      ring
    _ = coefficients δ ⬝ᵥ data := exact_span hf _
    _ = _ := by
      norm_num [coefficients, dotProduct, Fin.sum_univ_succ, defect, slope,
        constant_moment, first_moment]
      ring

theorem defect_limit : 0 < defect ∧
    Tendsto (fun δ => discrete δ - continuum δ) (𝓝[>] 0) (𝓝 defect) := by
  refine ⟨defect_positive, ?_⟩
  have h : Tendsto (fun δ : ℝ => defect + δ * slope) (𝓝[>] 0) (𝓝 defect) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.mul_const slope).const_add defect
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))] with δ h0 hs
  rw [discrete_value h0 hs.le, continuum_value h0]
  ring

/-- All tests in P₂ and KδP₂ on the physical neighborhood. -/
def FullFit (δ : ℝ) (v : J → ℝ) : Prop :=
  ∀ r : ℝ, r = 1 ∨ r = 1/δ → ∀ a b c d e f : ℝ,
    let P := fun z : ℂ => r * (a + b*z.re + c*z.im + d*z.re^2 + e*z.re*z.im + f*z.im^2)
    eval Finset.univ v (P ∘ nodes δ) = ∫ z in ball (0:ℂ) δ, P z

theorem normalized_test (δ : ℝ) (i : J) :
    ∃ a b c d e f : ℝ, tests δ i = fun z : ℂ =>
      1 * (a + b*z.re + c*z.im + d*z.re^2 + e*z.re*z.im + f*z.im^2) := by
  fin_cases i
  · refine ⟨1,0,0,0,0,0,?_⟩
    funext z
    norm_num [tests, basis]
  · refine ⟨0,δ⁻¹,0,0,0,0,?_⟩
    funext z
    norm_num [tests, basis, smul_eq_mul]
  · refine ⟨0,0,δ⁻¹,0,0,0,?_⟩
    funext z
    norm_num [tests, basis, smul_eq_mul]
  · refine ⟨0,0,0,(δ⁻¹)^2,0,0,?_⟩
    funext z
    norm_num [tests, basis, smul_eq_mul, mul_pow]
  · refine ⟨0,0,0,0,(δ⁻¹)^2,0,?_⟩
    funext z
    norm_num [tests, basis, smul_eq_mul]
    ring
  · refine ⟨0,0,0,0,0,(δ⁻¹)^2,?_⟩
    funext z
    norm_num [tests, basis, smul_eq_mul, mul_pow]

/-- Even with the entire pair of polynomial families imposed, the
weights are the only feasible vector and minimize the same objective. -/
theorem unique_full_fit {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/32) :
    FullFit δ (physical δ) ∧ ∀ v, FullFit δ v →
      v = physical δ ∧ cost (physical δ) ≤ cost v := by
  refine ⟨fun r _ => exact_quadratic hd hs r, ?_⟩
  intro v hv
  have h : N5MinimumNorm.samples (tests δ) (nodes δ) *ᵥ v =
      N5MinimumNorm.moments (tests δ) (volume.restrict (ball (0:ℂ) δ)) := by
    apply (N5MinimumNorm.constraints _ _ _ _).mpr
    intro i
    obtain ⟨a,b,c,d,e,f,he⟩ := normalized_test δ i
    rw [he]
    exact hv 1 (Or.inl rfl) a b c d e f
  have hB : LinearIndependent ℝ (N5MinimumNorm.samples (tests δ) (nodes δ)).row := by
    rw [samples_scaled hd]
    exact independent hd hs
  have hw := optimizer hd hs
  exact ⟨mulVec_injective_of_isUnit (linearIndependent_row_iff_isUnit.mp hB)
    (h.trans hw.1.symm), hw.2 _ h⟩

/-- The only off-line node is index 4. Evaluating x² − 1/256 there
isolates its signed coefficient exactly. -/
theorem moving_weight {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/32) :
    fitted δ 4 * (δ * (δ - 1/8)) = 4 * defect := by
  let c : J → ℝ := ![-1/256,0,0,1,0,0]
  have hf : design δ *ᵥ fitted δ = data := (isMinimum_weights (independent hd hs) _).1
  have he := exact_span hf c
  norm_num [eval, synthesis, relative, c, Fin.sum_univ_succ, dotProduct, constant_moment] at he
  unfold defect
  linarith only [he]

theorem variation_lower {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/32) :
    32 * defect * δ⁻¹ ≤ variation Finset.univ (physical δ) / δ^2 := by
  have hm := moving_weight hd hs
  have hn : fitted δ 4 < 0 := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos h
      (mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith : δ-1/8 ≤ 0))
    linarith only [hh, hm, defect_positive]
  have he : 32 * defect * δ⁻¹ ≤ |fitted δ 4| := by
    rw [← div_eq_mul_inv, div_le_iff₀ hd, abs_of_neg hn]
    have hh := mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg δ)
    linarith only [hh, hm]
  apply he.trans
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = |physical δ 4| := by
      rw [physical, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg δ), mul_comm]
    _ ≤ _ := Finset.single_le_sum (f := fun j => |physical δ j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- The absolute weights cannot be bounded by a constant times the
disk area along this family. -/
theorem variation_diverges :
    Tendsto (fun δ => variation Finset.univ (physical δ) / δ^2) (𝓝[>] 0) atTop := by
  have hh : 0 < 32 * defect := mul_pos (by norm_num) defect_positive
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero.const_mul_atTop hh)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))] with δ h0 hs
  exact variation_lower h0 hs.le

theorem fails_consistency :
    ¬ Tendsto (fun δ => discrete δ - continuum δ) (𝓝[>] 0) (𝓝 0) := by
  intro h
  exact defect_positive.ne' (tendsto_nhds_unique defect_limit.2 h)

#print axioms unique_full_fit
#print axioms variation_diverges
#print axioms fails_consistency
#print axioms lower_moment
#print axioms continuum_value
#print axioms discrete_value
#print axioms defect_limit

end Applications.N5RefinementLimit
