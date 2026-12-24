module

public import NonLocalLib.Application.E6EulerSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The full smooth spatial identity for each Euler step

For compactly supported smooth tests the second difference cancels
the singularity at zero. The resulting kernel is integrable jointly in
position and increment, so the two orders of integration agree.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerWeakStep
open MeasureTheory Filter Real Topology E6Mild E6MildTests E6Conservation
open E5Tests E12Energy Set E6StepMoment E6EulerSpatial E6TimePairing
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {σ c m a h B : ℝ}

theorem quadratic (hc : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x h, |second φ x h| ≤ M*(min ‖h‖ 1)^(2:ℝ) := by
  obtain ⟨L,hL⟩ := hc.continuous.bounded_above_of_compact_support hk
  let D := |L| + 1
  have hD : 0 < D := by unfold D; positivity
  let ψ := fun z => φ z / D
  have hc' : ContDiff ℝ 2 ψ := hc.div_const D
  have hk' : HasCompactSupport ψ := by
    refine IsCompact.of_isClosed_subset hk (isClosed_tsupport ψ) ?_
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    apply subset_tsupport
    intro he
    apply hz
    change φ z = 0 at he
    rw [show ψ z = φ z / D by rfl,he,zero_div]
  have hψ (z : E) : |ψ z| ≤ 1 := by
    rw [show ψ z = φ z / D by rfl,abs_div,abs_of_pos hD,div_le_iff₀ hD,
      ← Real.norm_eq_abs]
    unfold D
    linarith only [hL z,le_abs_self L]
  obtain ⟨M,hM,hB⟩ := second_bound hc' hk' hψ
  refine ⟨M*D,mul_nonneg hM hD.le,?_⟩
  intro x h
  have h₁ := hB x h
  have he : second ψ x h = second φ x h / D := by unfold second ψ; ring
  rw [he,abs_div,abs_of_pos hD,div_le_iff₀ hD] at h₁
  exact h₁.trans_eq (by ring)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}

theorem finite (hc : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ)
    (hg : Integrable (gain 2 a) μ) :
    Integrable (fun z : E × E => radial a z.1 * second φ z.2 z.1) (μ.prod μ) := by
  obtain ⟨M,hM,hB⟩ := quadratic hc hk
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
  exact hv

theorem move (hd : ContDiff ℝ 2 φ) (hk : HasCompactSupport φ)
    (hg : Integrable (gain 2 a) μ) (hu : Measurable u) (hb : Cap μ u B) (c : ℝ) :
    (∫ h, c*radial a h * ∫ x, (u (x+h)-u x)*(φ (x+h)-φ x) ∂μ ∂μ) =
      ∫ x, u x*E6Conservation.image μ a c φ x ∂μ := by
  let F := fun z : E × E => c*(radial a z.1*second φ z.2 z.1*u z.2)
  have hf : Integrable F (μ.prod μ) := by
    apply Integrable.const_mul
    apply (finite hd hk hg).mul_bdd (hu.comp measurable_snd).aestronglyMeasurable (c := B)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb] with z hz
    rw [Function.comp_apply,Real.norm_eq_abs]
    exact hz
  have hi : Integrable φ μ := hd.continuous.integrable_of_hasCompactSupport hk
  trans ∫ z, F z ∂μ.prod μ
  · rw [integral_prod _ hf]
    apply integral_congr_ae
    exact Eventually.of_forall fun h => by
      simp only
      rw [both hi hu hb,← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by unfold F; ring
  rw [integral_prod_symm _ hf]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only
    rw [E6Conservation.image,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun h => by unfold F; ring

theorem identity_step [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hm : 0 < m) {J : Resolver μ} (hJ : Stationary μ (jumps μ σ c) m J)
    (hh : 0 < h) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (f : bounded μ) :
    lin μ φ (J h f).val - lin μ φ f.val =
      -h*E6Mild.dual μ m (E6Conservation.image μ (exponent E σ) c φ) (J h f).val := by
  obtain ⟨G,hs⟩ := hJ h hh f
  obtain ⟨W,hW⟩ := E6EulerCore.smooth (μ := μ) hσ hc hk hd
  have ht : Test (jumps μ σ c) φ W := ⟨hW,hk.exists_bound_of_continuous hd.continuous⟩
  have hi : E6Jump.Trace μ m φ := by
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hd.continuous
    apply finite_power (le_add_of_nonneg_right (inv_nonneg.mpr hm.le))
      (hd.continuous.integrable_of_hasCompactSupport hk) (B := B)
    exact Eventually.of_forall fun x => by rw [← Real.norm_eq_abs]; exact hB x
  have he := hs.equation _ _ ht hi
  obtain ⟨D,_,hD⟩ := E6StepMoment.bound (J h f)
  have hb : Cap μ (pressure m ∘ ((J h f).val : E → ℝ)) (D^m) := by
    filter_upwards [hD] with x hx
    rw [Function.comp_apply,E6Dissipation.size hm]
    exact rpow_le_rpow (abs_nonneg _) hx hm.le
  have hg : Integrable (gain 2 (exponent E σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ.1) (add_lt_add_right hσ.2 _)
  rw [real_inner_smul_left,translate hc hs.power hW,
    move (hd.of_le (by norm_num)) hk hg hs.power.meas hb,← neg_mul] at he
  exact he

#print axioms identity_step

end NonLocalLib.Application.E6EulerWeakStep
