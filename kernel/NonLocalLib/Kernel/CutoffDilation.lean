module

public import NonLocalLib.Kernel.PowerPairing
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Critical dilation of a bounded cutoff image

The Haar scaling is proved on the space factor. The time factor may be any
finite measure. The endpoint bound is uniform even when the dual norm does
not decay. The critical pairing lemma then uses the given integrable density.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Cutoff
open Filter MeasureTheory Real Topology Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {D : E → ℝ} {R σ q m : ℝ}

def dilate (σ R : ℝ) (D : E → ℝ) (x : E) := R ^ (-σ) * |D (R⁻¹ • x)|

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dilation_nonneg (hR : 0 < R) (x : E) : 0 ≤ dilate σ R D x :=
  mul_nonneg (rpow_nonneg hR.le _) (abs_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dilation_power (hR : 0 < R) (x : E) :
    dilate σ R D x ^ q = R ^ (-σ * q) * |D (R⁻¹ • x)| ^ q := by
  rw [dilate, mul_rpow (rpow_nonneg hR.le _) (abs_nonneg _), ← rpow_mul hR.le]

theorem integral_dilation (hR : 0 < R) (D : E → ℝ) (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] (σ q : ℝ) :
    (∫ x, dilate σ R D x ^ q ∂μ) =
      R ^ ((finrank ℝ E : ℝ) - σ*q) * ∫ x, |D x| ^ q ∂μ := by
  simp_rw [dilation_power hR]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg μ (fun x => |D x| ^ q) hR.le,
    smul_eq_mul, ← rpow_natCast, ← mul_assoc, ← rpow_add hR]
  congr 2
  ring

theorem integrable_dilation (hR : 0 < R) (hD : Integrable (fun x => |D x| ^ q) μ) :
    Integrable (fun x => dilate σ R D x ^ q) μ := by
  simp_rw [dilation_power hR]
  exact (hD.comp_smul (inv_ne_zero hR.ne')).const_mul _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem limit_dilation {L : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    (hσ : 0 < σ) {M : ℝ} (hD : ∀ x, |D x| ≤ M) (x : E) :
    Tendsto (fun n => dilate σ (L n) D x) atTop (𝓝 0) := by
  have h : Tendsto (fun n => L n ^ (-σ) * M) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_rpow_neg_atTop hσ).comp hl).mul_const M
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
    exact dilation_nonneg hn _
  · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_le_mul_of_nonneg_left (hD _) (rpow_nonneg hn.le _)

/-- The critical exponent is included. Only the space-time density needs an
L¹ bound. No global boundedness of the density or choice of a tail radius
uniform in time is used. -/
theorem criticalDilation {L : ℕ → ℝ} (hL : ∀ n, 1 ≤ L n)
    (hl : Tendsto L atTop atTop) (hσ : 0 < σ)
    (hm : 0 < m) (hm1 : m < 1)
    (dim : (finrank ℝ E : ℝ) * (1-m) ≤ σ)
    {M : ℝ} (hD : ∀ x, |D x| ≤ M)
    (hi : Integrable (fun x => |D x| ^ (1 / (1-m))) μ)
    {F : E × Y → ℝ} (hf : Integrable F (μ.prod ν)) (hn : ∀ z, 0 ≤ F z)
    (hD1 : Integrable D μ) :
    Tendsto (fun n => ∫ z, F z ^ m * dilate σ (L n) D z.1 ∂(μ.prod ν)) atTop (𝓝 0) := by
  let p : ℝ := 1 / (1-m)
  have hpos : ∀ n, 0 < L n := fun n => zero_lt_one.trans_le (hL n)
  have hpow : (finrank ℝ E : ℝ) - σ*p ≤ 0 := by
    dsimp [p]
    rw [sub_nonpos, ← mul_div_assoc, mul_one, le_div_iff₀ (sub_pos.mpr hm1)]
    exact dim
  have ht : ∀ n, Integrable (fun z => F z ^ m * dilate σ (L n) D z.1) (μ.prod ν) := by
    intro n
    have hd : Integrable (fun z : E × Y => dilate σ (L n) D z.1) (μ.prod ν) :=
      (((hD1.comp_smul (inv_ne_zero (hpos n).ne')).abs).const_mul _).comp_fst ν
    have hdq := (integrable_dilation (σ := σ) (hpos n) hi).comp_fst ν
    refine (hf.add hdq).mono' (((continuous_rpow_const hm.le).comp_aestronglyMeasurable
      hf.aestronglyMeasurable).mul hd.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun z => ?_
    have hz := dilation_nonneg (D := D) (σ := σ) (hpos n) z.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (hn z) _) hz)]
    simpa using scaledYoung (hn z) hz zero_lt_one hm hm1
  let B := (∫ x, |D x| ^ p ∂μ) * ∫ _ : Y, (1:ℝ) ∂ν
  apply criticalPair (G := fun n z => dilate σ (L n) D z.1) (B := B)
    hm hm1 hf hn (fun n z => dilation_nonneg (hpos n) z.1)
    (fun n => (integrable_dilation (σ := σ) (hpos n) hi).comp_fst ν) ht
  · intro n
    have h := integral_prod_mul (μ := μ) (ν := ν)
      (fun x => dilate σ (L n) D x ^ p) (fun _ : Y => (1:ℝ))
    simp only [mul_one] at h
    change (∫ z : E × Y, dilate σ (L n) D z.1 ^ p ∂(μ.prod ν)) ≤ B
    rw [h, integral_dilation (hpos n)]
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => zero_le_one)
    exact mul_le_of_le_one_left (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_le_one_of_one_le_of_nonpos (hL n) hpow)
  · exact Eventually.of_forall fun z => limit_dilation hl hσ hD z.1

end NonLocalLib.Kernel.Cutoff
