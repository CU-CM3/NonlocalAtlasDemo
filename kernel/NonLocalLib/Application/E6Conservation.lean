module

public import NonLocalLib.Application.E12Energy
public import NonLocalLib.Application.E6Mass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# E6 · Mass conservation from the distributional fractional diffusion equation

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011).
Theorem 9.3 on p. 31, equations (1.3), (9.2) and (9.3). Write the
singular integral symmetrically with half the normalization in c.
We derive the cutoff image, its scaling, boundedness and integrability.
The critical case uses the uniform-integrability argument of E6Mass.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Conservation
open Real MeasureTheory Set Metric Filter Topology NonLocalLib.Kernel E12Energy Module
open NonLocalLib.Kernel.Cutoff
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {a σ c M m R : ℝ}

def second (φ : E → ℝ) (x h : E) := 2 * φ x - φ (x+h) - φ (x-h)

theorem second_bound (hc : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ)
    (h1 : ∀ x, |φ x| ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x h, |second φ x h| ≤ M * (min ‖h‖ 1) ^ (2:ℝ) := by
  have hd := hc.differentiable (by decide)
  have h2 : ContDiff ℝ 1 (fderiv ℝ φ) := hc.fderiv_right (by norm_num)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hk.fderiv ℝ) h2 one_ne_zero
  refine ⟨max (2*(L:ℝ)) 4,le_trans (by norm_num) (le_max_right _ _),?_⟩
  intro x h
  rw [rpow_two]
  rcases le_total ‖h‖ 1 with he|he
  · rw [min_eq_left he]
    let g := fun t : ℝ => φ (x+t • h) + φ (x-t • h)
    let d := fun t : ℝ => (fderiv ℝ φ (x+t • h)-fderiv ℝ φ (x-t • h)) h
    have hg (t : ℝ) : HasDerivAt g (d t) t := by
      have hh : HasDerivAt (fun t : ℝ => t • h) h t := by
        simpa using (hasDerivAt_id' t).smul_const h
      have ha := (hd (x+t • h)).hasFDerivAt.comp_hasDerivAt t (hh.const_add x)
      have hb := (hd (x-t • h)).hasFDerivAt.comp_hasDerivAt t (hh.const_sub x)
      have hh' := ha.add hb
      rw [map_neg,← sub_eq_add_neg] at hh'
      exact hh'
    have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖d t‖ ≤ 2*(L:ℝ)*‖h‖^2 := by
      apply (ContinuousLinearMap.le_opNorm _ h).trans
      have hl := hL.dist_le_mul (x+t • h) (x-t • h)
      rw [dist_eq_norm,dist_eq_norm] at hl
      apply (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
      have hs : ‖x+t • h-(x-t • h)‖ ≤ 2*‖h‖ := by
        rw [show x+t • h-(x-t • h) = t • h + t • h by abel]
        apply (norm_add_le _ _).trans
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        linarith only [mul_le_of_le_one_left (norm_nonneg h) ht.2]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs L.coe_nonneg)
        (norm_nonneg _)).trans_eq (by ring)

    have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hg t).hasDerivWithinAt) hb (right_mem_Icc.mpr zero_le_one)
      (left_mem_Icc.mpr zero_le_one)
    rw [Real.norm_eq_abs,zero_sub,norm_neg,norm_one,mul_one] at hh
    have hh' : second φ x h = g 0 - g 1 := by simp [second,g]; ring
    rw [hh']
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [min_eq_right he,one_pow,mul_one]
    apply le_trans _ (le_max_right _ _)
    rw [second,abs_le]
    constructor <;> linarith only [(abs_le.mp (h1 x)).1,(abs_le.mp (h1 x)).2,
      (abs_le.mp (h1 (x+h))).1,(abs_le.mp (h1 (x+h))).2,(abs_le.mp (h1 (x-h))).1,
      (abs_le.mp (h1 (x-h))).2]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Symmetric second-difference integral with half-normalization c. -/
def image (μ : Measure E) (a c : ℝ) (φ : E → ℝ) (x : E) :=
  c * ∫ h, radial a h * second φ x h ∂μ

theorem image_control (hc : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ)
    (h1 : ∀ x, |φ x| ≤ 1) (hg : Integrable (gain 2 a) μ) (c : ℝ) :
    Integrable (image μ a c φ) μ ∧ ∃ C, ∀ x, |image μ a c φ x| ≤ C := by
  obtain ⟨M,hM,hB⟩ := second_bound hc hk h1
  let g := fun h : E => M * gain 2 a h
  let F := fun z : E × E => radial a z.1 * second φ z.2 z.1
  have hm := hc.continuous.measurable
  have hg' : Integrable g μ := hg.const_mul M
  have hF : Measurable F := by
    unfold F second radial
    fun_prop
  have hle (x h : E) : ‖F (h,x)‖ ≤ g h := by
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (rad_nn _ _)]
    apply (mul_le_mul_of_nonneg_left (hB x h) (rad_nn a h)).trans
    unfold g gain
    exact le_of_eq (by ring)
  have hn (h : E) : 0 ≤ g h := mul_nonneg hM (gain_pos _ _ _)
  let χ := (tsupport φ).indicator (fun _ : E => (1:ℝ))
  have hχ : Integrable χ μ :=
    (integrableOn_const (IsCompact.measure_lt_top hk).ne).integrable_indicator
      (isClosed_tsupport φ).measurableSet
  have hχ' (x : E) : 0 ≤ χ x := indicator_nonneg (fun _ _ => zero_le_one) _
  have hh (x : E) (hx : φ x ≠ 0) : χ x = 1 :=
    indicator_of_mem (subset_tsupport φ hx) _
  have hsup (h x : E) : ‖F (h,x)‖ ≤ g h * (χ x + χ (x+h) + χ (x-h)) := by
    by_cases hz : φ x = 0 ∧ φ (x+h) = 0 ∧ φ (x-h) = 0
    · simp only [F,second,hz.1,hz.2.1,hz.2.2,mul_zero,sub_zero,norm_zero]
      exact mul_nonneg (hn h) (add_nonneg (add_nonneg (hχ' _) (hχ' _)) (hχ' _))
    apply (hle x h).trans
    apply le_mul_of_one_le_right (hn h)
    have hh' : φ x ≠ 0 ∨ φ (x+h) ≠ 0 ∨ φ (x-h) ≠ 0 := by tauto
    rcases hh' with ht|ht|ht <;> linarith [hh _ ht,hχ' x,hχ' (x+h),hχ' (x-h)]
  have hm' (h : E) : Integrable (fun x => g h * (χ x + χ (x+h) + χ (x-h))) μ :=
    ((hχ.add (hχ.comp_add_right h)).add (hχ.comp_sub_right h)).const_mul _
  have hi (h : E) : Integrable (fun x => F (h,x)) μ :=
    (hm' h).mono' (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hsup h))
  have hv : Integrable F (μ.prod μ) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨Eventually.of_forall hi,?_⟩
    let W := ∫ x, χ x ∂μ
    refine (hg'.mul_const (W+W+W)).mono'
      hF.norm.aestronglyMeasurable.integral_prod_right' ?_
    refine Eventually.of_forall fun h => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    apply (integral_mono (hi h).norm (hm' h) (hsup h)).trans
    have ha : Integrable (fun x => χ x + χ (x+h)) μ := hχ.add (hχ.comp_add_right h)
    rw [integral_const_mul,integral_add ha (hχ.comp_sub_right h),
      integral_add hχ (hχ.comp_add_right h),integral_add_right_eq_self,integral_sub_right_eq_self]
  refine ⟨hv.integral_prod_right.const_mul c, |c| * (∫ h, g h ∂μ),?_⟩
  intro x
  rw [image,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hx : Integrable (fun h => F (h,x)) μ :=
    hg'.mono' (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (hle x))
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hx.norm hg' (hle x))

def scale (R : ℝ) (φ : E → ℝ) (x : E) := φ (R⁻¹ • x)

def exponent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : ℝ) :=
  (finrank ℝ E : ℝ) + σ

theorem image_scale (μ : Measure E) [μ.IsAddHaarMeasure] (hR : 0 < R)
    (σ c : ℝ) (φ : E → ℝ) (x : E) :
    image μ (exponent E σ) c (scale R φ) x =
      R^(-σ) * image μ (exponent E σ) c φ (R⁻¹ • x) := by
  let d := exponent E σ
  let f := fun h => radial d h * second φ (R⁻¹ • x) h
  have hs (h : E) : radial d h * second (scale R φ) x h =
      R^(-d) * f (R⁻¹ • h) := by
    have hr : radial d h = R^(-d) * radial d (R⁻¹ • h) := by
      have he := norm_smul R (R⁻¹ • h)
      rw [smul_inv_smul₀ hR.ne',Real.norm_eq_abs,abs_of_pos hR] at he
      unfold radial
      rw [he,mul_rpow hR.le (norm_nonneg _)]
    have hφ : second (scale R φ) x h = second φ (R⁻¹ • x) (R⁻¹ • h) := by
      simp only [second,scale,smul_add,smul_sub]
    rw [hr,hφ,mul_assoc]
  change c * (∫ h, radial d h * second (scale R φ) x h ∂μ) =
    R^(-σ) * (c * (∫ h, f h ∂μ))
  simp_rw [hs]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg μ f hR.le,
    smul_eq_mul,← rpow_natCast,← mul_assoc (R ^ (-d)),← rpow_add hR,
    show -d + (finrank ℝ E : ℝ) = -σ by unfold d exponent; ring]
  ring

def radius (n : ℕ) := (n:ℝ) + 1

theorem radius_ge (n : ℕ) : 1 ≤ radius n := le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem radius_top : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem exhaust (β : ContDiffBump (0:E)) (μ : Measure E) :
    Exhausts μ (fun n => scale (radius n) β) := by
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · exact (β.continuous.comp (continuous_const.smul continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => (abs_of_nonneg (β.nonneg (x := (radius n)⁻¹ • x))).trans_le β.le_one
  · refine Eventually.of_forall fun x => ?_
    have h := (radius_top.inv_tendsto_atTop).smul_const x
    rw [zero_smul] at h
    have h' := β.continuous.continuousAt.tendsto.comp h
    rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)] at h'
    exact h'

/-- Odd power used by (1.1), including signed initial data. -/
def signed (m t : ℝ) := if t < 0 then -|t|^m else |t|^m

theorem signed_abs (m t : ℝ) : |signed m t| = |t|^m := by
  unfold signed
  split <;> simp only [abs_neg,abs_of_nonneg (rpow_nonneg (abs_nonneg t) m)]

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {u f : E → ℝ} {F : E × Y → ℝ}

/-- Endpoint form of the weak equation against general smooth spatial
tests on a time interval. For (1.3), c is half the kernel normalization. -/
def Distributional (μ : Measure E) (ν : Measure Y) (σ c m : ℝ)
    (f u : E → ℝ) (F : E × Y → ℝ) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    Integrable (fun z => signed m (F z) * image μ (exponent E σ) c ψ z.1) (μ.prod ν) ∧
    (∫ x, (u x-f x)*ψ x ∂μ) =
      -(∫ z, signed m (F z) * image μ (exponent E σ) c ψ z.1 ∂μ.prod ν)

omit [IsFiniteMeasure ν] in
theorem flux_test (he : Distributional μ ν σ c m f u F) (β : ContDiffBump (0:E)) (n : ℕ) :
    |change μ (fun n => scale (radius n) β) u f n| ≤
      ∫ z, |F z| ^ m * dilate σ (radius n) (image μ (exponent E σ) c β) z.1 ∂μ.prod ν := by
  have hR := zero_lt_one.trans_le (radius_ge n)
  have hs : ContDiff ℝ ∞ (scale (radius n) β) :=
    β.contDiff.comp (contDiff_const.smul contDiff_id)
  have hk := β.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')
  have h := (he _ hs hk).2
  rw [change,h,abs_neg,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,signed_abs,image_scale μ hR,abs_mul,
    abs_of_nonneg (rpow_nonneg hR.le _)]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] [IsFiniteMeasure ν] in
theorem power_int (hm : 1 ≤ m) (h : Integrable F (μ.prod ν))
    (hM : ∀ᵐ z ∂μ.prod ν, |F z| ≤ M) : Integrable (fun z => |F z|^m) (μ.prod ν) := by
  have hp := zero_le_one.trans hm
  have hd := sub_nonneg.mpr hm
  refine (h.abs.mul_const (max M 0 ^ (m-1))).mono'
    ((continuous_rpow_const hp).comp_aestronglyMeasurable h.abs.aestronglyMeasurable) ?_
  filter_upwards [hM] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  have he := rpow_add_of_nonneg (abs_nonneg (F z)) (show (0:ℝ) ≤ 1 by norm_num) hd
  rw [show (1:ℝ)+(m-1) = m by ring,rpow_one] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _)
    (hz.trans (le_max_left M 0)) hd) (abs_nonneg _)

theorem slab_mass [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hd : (finrank ℝ E : ℝ)*(1-m) ≤ σ)
    (hf : Integrable f μ) (hu : Integrable u μ) (hF : Integrable F (μ.prod ν))
    (hb : 1 ≤ m → ∃ M : ℝ, ∀ᵐ z ∂μ.prod ν, |F z| ≤ M)
    (he : Distributional μ ν σ c m f u F) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
  let β : ContDiffBump (0:E) := ⟨1,2,zero_lt_one,one_lt_two⟩
  have hb' (x : E) : |β x| ≤ 1 := (abs_of_nonneg β.nonneg).trans_le β.le_one
  have hg := gain_int μ (show (finrank ℝ E : ℝ) < exponent E σ from lt_add_of_pos_right _ hσ.1)
    (show exponent E σ < (finrank ℝ E : ℝ) + 2 from add_lt_add_right hσ.2 _)
  obtain ⟨hD,C,hC⟩ := image_control (φ := β) (β.contDiff (n := 2)) β.hasCompactSupport hb' hg c
  rcases lt_or_ge m 1 with h|h
  · exact E6.criticalMass hu hf (exhaust β μ) radius_ge radius_top hσ.1 hm h hd hC hD
      hF.abs (fun z => abs_nonneg _) (flux_test he β)
  · obtain ⟨M,hM⟩ := hb h
    exact E6.integrablePowerMass hu hf (exhaust β μ) radius_ge radius_top hσ.1 hC hD
      (power_int h hF hM) (flux_test he β)

variable {U : ℝ → E → ℝ} {b t : ℝ}

abbrev slab (μ : Measure E) (a b : ℝ) := μ.prod (volume.restrict (Ioc a b))

def speed (U : ℝ → E → ℝ) (z : E × ℝ) := deriv (fun t => U t z.1) z.2
def path (U : ℝ → E → ℝ) (z : E × ℝ) := U z.2 z.1

/-- The strong equation tested in space at almost every time.
Only the slow and linear cases need a bound for positive times. -/
structure StrongStrip (μ : Measure E) (σ c m a b : ℝ) (U : ℝ → E → ℝ) : Prop where
  ac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => U t x) a b
  finite : Integrable (speed U) (slab μ a b)
  mass : Integrable (path U) (slab μ a b)
  bound : 1 ≤ m → ∃ M : ℝ, ∀ᵐ z ∂slab μ a b, |path U z| ≤ M
  equation : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    Integrable (fun z => signed m (path U z) * image μ (exponent E σ) c ψ z.1)
        (slab μ a b) ∧
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      (∫ x, speed U (x,t) * ψ x ∂μ) =
        -(∫ x, signed m (U t x) * image μ (exponent E σ) c ψ x ∂μ)

theorem endpoint (hab : a ≤ b) (h : StrongStrip μ σ c m a b U) :
    Distributional μ (volume.restrict (Ioc a b)) σ c m (U a) (U b) (path U) := by
  intro ψ hd hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨hi,he⟩ := h.equation ψ hd hc
  have hg : Integrable (fun z => speed U z * ψ z.1) (slab μ a b) :=
    h.finite.mul_bdd (hd.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hC z.1)
  refine ⟨hi,?_⟩
  have h1 : (∫ x, (U b x - U a x) * ψ x ∂μ) =
      ∫ z, speed U z * ψ z.1 ∂slab μ a b := by
    rw [integral_prod _ hg]
    apply integral_congr_ae
    filter_upwards [h.ac] with x hx
    have hf := hx.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hab] at hf
    dsimp only [speed]
    rw [integral_mul_const,hf]
  rw [h1,integral_prod_symm _ hg,integral_prod_symm _ hi,← integral_neg]
  exact integral_congr_ae he

structure Solution (μ : Measure E) (σ c m : ℝ) (f : E → ℝ) (U : ℝ → E → ℝ) : Prop where
  datum : Integrable f μ
  finite : ∀ t > 0, Integrable (U t) μ
  initial : Tendsto (fun s => ∫ x, |U s x-f x| ∂μ) (𝓝[>] 0) (𝓝 0)
  strong : ∀ a b, 0 < a → a < b → StrongStrip μ σ c m a b U

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem initial_limit (hf : Integrable f μ) (hi : ∀ t > 0, Integrable (U t) μ)
    (hl : Tendsto (fun s => ∫ x, |U s x-f x| ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => ∫ x, U s x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← integral_sub (hi _ hs) hf]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => U s x - f x) (μ := μ)

-- archived version: E6-t9-3@2
/-- Equation (9.2) for arbitrary spatial tests follows from the strong
equation. The cutoff family, (9.3), both kernel estimates, the critical
limit and the passage to the L¹ initial datum are all derived. -/
theorem conservation [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hd : max ((finrank ℝ E : ℝ)-σ) 0 / (finrank ℝ E : ℝ) ≤ m)
    (h : Solution μ σ c m f U) (ht : 0 < t) :
    (∫ x, U t x ∂μ) = ∫ x, f x ∂μ := by
  have hn : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hd' : (finrank ℝ E : ℝ)*(1-m) ≤ σ := by
    have h0 := (le_max_left _ _).trans ((div_le_iff₀ hn).mp hd)
    linarith
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (initial_limit h.datum h.finite h.initial)
  filter_upwards [Ioo_mem_nhdsGT ht] with r hr
  have hs := h.strong r t hr.1 hr.2
  exact slab_mass hσ hm hd' (h.finite _ hr.1) (h.finite _ ht) hs.mass hs.bound (endpoint hr.2.le hs)

#print axioms conservation

end NonLocalLib.Application.E6Conservation
