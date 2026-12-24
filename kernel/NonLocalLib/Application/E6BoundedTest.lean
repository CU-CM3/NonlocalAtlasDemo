module

public import NonLocalLib.Application.E6TimePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The strong equation implies the very weak formulation

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1,
PDF pp. 27–28. Derive (8.8) from the strong equation for spatial
tests on positive strips. The spatial tests may have arbitrary signs.
Each test may have its own null set of exceptional times.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6BoundedTest
open MeasureTheory Real Set Filter Topology Module
open NonLocalLib.Kernel.ImplicitFlow E12Energy E6Conservation E6Mild E6MildTests E6TimePairing
open scoped NNReal ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × E → ℝ} {m σ c t a b R M L : ℝ}

theorem signed_pressure (hm : 0 < m) (x : ℝ) : signed m x = pressure m x := by
  rcases lt_or_ge x 0 with h|h
  · rw [signed,ite_eq_left h,abs_of_neg h,pressure,max_eq_right h.le,
      max_eq_left (neg_nonneg.mpr h.le),zero_rpow hm.ne',zero_sub]
  rw [signed,ite_eq_right h.not_gt,abs_of_nonneg h,pressure,max_eq_left h,
    max_eq_right (neg_nonpos.mpr h),zero_rpow hm.ne',sub_zero]

omit [NormedSpace ℝ E] in
theorem slice_support (hk : HasCompactSupport φ) (t : ℝ) :
    HasCompactSupport (slice φ t) := by
  have hs : IsCompact (Prod.snd '' tsupport φ) := IsCompact.image hk continuous_snd
  apply IsCompact.of_isClosed_subset hs (isClosed_tsupport _)
  exact closure_minimal (fun x h => ⟨(t,x),subset_tsupport φ h,rfl⟩) hs.isClosed

theorem time_derivative (hc : ContDiff ℝ ∞ φ) (t : ℝ) (x : E) :
    HasDerivAt (fun s => slice φ s x) (dt φ t x) t := by
  have hi : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact ((hc.differentiable (by norm_num)) (t,x)).hasFDerivAt.comp_hasDerivAt t hi

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {W : ℝ → E → ℝ}
    {U : ℝ≥0 → Lp ℝ 1 μ} {ψ : E → ℝ}

/-- A single representative on strictly positive time intervals. -/
def Strong (μ : Measure E) (σ c m : ℝ) (U : ℝ≥0 → Lp ℝ 1 μ) : Prop :=
  ∃ W : ℝ → E → ℝ, (∀ t > 0, (U t.toNNReal : E → ℝ) =ᵐ[μ] W t) ∧
    ∀ a b, 0 < a → a < b → StrongStrip μ σ c m a b W

def lift (U : ℝ≥0 → Lp ℝ 1 μ) (t : ℝ) := U t.toNNReal

theorem strip_test (hm : 0 < m) (hU : Strong μ σ c m U)
    (ha : 0 < a) (hab : a < b) (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hB : Bounded ψ M) :
    lin μ ψ (lift U b) - lin μ ψ (lift U a) =
      -(∫ t in a..b, dual μ m (E6Conservation.image μ (exponent E σ) c ψ) (lift U t)) := by
  obtain ⟨W,hrep,hS⟩ := hU
  obtain ⟨hf,he⟩ := endpoint hab.le (hS a b ha hab) ψ hc hk
  have h₁ : lin μ ψ (lift U b) - lin μ ψ (lift U a) =
      ∫ x, (W b x - W a x)*ψ x ∂μ := by
    rw [lin,lin,← integral_sub (hB.finite _) (hB.finite _)]
    apply integral_congr_ae
    filter_upwards [hrep a ha,hrep b (ha.trans hab)] with x hx hy
    simp only [lift,hx,hy,sub_mul]
  rw [h₁,he,intervalIntegral.integral_of_le hab.le,integral_prod_symm _ hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply integral_congr_ae
  filter_upwards [hrep t (ha.trans ht.1)] with x hx
  simp only [path,lift,hx,signed_pressure hm]

theorem fixed_derivative (hm : 0 < m) (hm1 : m ≤ 1) (ht : 0 < t)
    (hU : Strong μ σ c m U) (hT : Continuous U) (hc : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hB : Bounded ψ M)
    (hI : Profile μ (E6Conservation.image μ (exponent E σ) c ψ) L) :
    HasDerivAt (fun s => lin μ ψ (lift U s))
      (-dual μ m (E6Conservation.image μ (exponent E σ) c ψ) (lift U t)) t := by
  let f := fun s => dual μ m (E6Conservation.image μ (exponent E σ) c ψ) (lift U s)
  have hf : Continuous f := (dual_continuous hI hm hm1).comp
    (hT.comp continuous_real_toNNReal)
  have hd : HasDerivAt (fun s => ∫ x in t/2..s, f x) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  refine (hd.const_sub (lin μ ψ (lift U (t/2)))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (half_lt_self ht)] with b hb
  exact sub_eq_iff_eq_add'.mp (strip_test hm hU (half_pos ht) hb hc hk hB) |>.trans
    (by unfold f; ring)


theorem bounded_weak [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hm1 : m ≤ 1) (hU : Strong μ σ c m U) (hT : Continuous U) :
    VeryWeak μ σ c m U := by
  intro R hR φ hc hk hs
  have hc₂ : ContDiff ℝ 2 φ := hc.of_le (by norm_num)
  have hg : Integrable (gain 2 (exponent E σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ.1) (add_lt_add_right hσ.2 _)
  obtain ⟨L,hL⟩ := time_profile μ hc₂ hk
  obtain ⟨M,hM⟩ := space_profile hc₂ hk hg c
  obtain ⟨K,hK⟩ := hc.continuous.bounded_above_of_compact_support hk
  have hB (t : ℝ) : Bounded (slice φ t) K :=
    ⟨(hc.continuous.comp (continuous_const.prodMk continuous_id)).measurable,
      fun x => by rw [← Real.norm_eq_abs]; exact hK (t,x)⟩
  have hd : Continuous (fderiv ℝ φ) :=
    (show ContDiff ℝ 1 (fderiv ℝ φ) from hc₂.fderiv_right (by norm_num)).continuous
  have hD (t : ℝ) : Bounded (dt φ t) L :=
    ⟨((hd.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const).measurable,
      (hL t).bound⟩
  let F := fun t => lin μ (slice φ t) (lift U t)
  let A := fun t => lin μ (dt φ t) (lift U t)
  let B := fun t => dual μ m (spatial μ (exponent E σ) c φ t) (lift U t)
  have ht : Continuous (lift U) := hT.comp continuous_real_toNNReal
  have hF : Continuous F := lin_continuous ht hB
    (fun x => hc.continuous.comp (continuous_id.prodMk continuous_const))
  have hA : Continuous A := lin_continuous ht hD
    (fun x => (hd.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
  have hf (t : ℝ) (ht' : 0 < t) : HasDerivAt F (A t - B t) t := by
    have hc' : ContDiff ℝ ∞ (slice φ t) := hc.comp (contDiff_const.prodMk contDiff_id)
    rw [sub_eq_add_neg]
    exact E6TimePairing.product ht hB hD (time_derivative hc)
      (fixed_derivative hm hm1 ht' hU hT hc' (slice_support hk t) (hB t) (hM t))
  have ha : IntegrableOn A (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp (hA.intervalIntegrable _ _)
  have hb : IntegrableOn B (Ioc 0 R) := by
    have hc' : Continuous (fun t => 4*M*‖lift U t‖^m) :=
      continuous_const.mul (ht.norm.rpow_const fun _ => Or.inr hm.le)
    have hi : IntegrableOn (fun t => 4*M*‖lift U t‖^m) (Ioc 0 R) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (hc'.intervalIntegrable _ _)
    apply hi.mono'
    · apply (hA.measurable.sub (measurable_deriv F)).aestronglyMeasurable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
      rw [Pi.sub_apply,(hf t h.1).deriv,sub_sub_cancel]
    · exact Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        exact dual_bound (hM t) hm hm1 _
  have hz (s : ℝ) (hz' : s ∉ Ioo (0:ℝ) R) : F s = 0 := by
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun x => by
      change lift U s x * φ (s,x) = 0
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz' (hs h).1),mul_zero]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t => A t - B t) hR.le hF.continuousOn (fun t h => hf t h.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (ha.sub hb))
  rw [intervalIntegral.integral_of_le hR.le,integral_sub ha hb,
    hz R (by simp),hz 0 (by simp),sub_zero] at he
  have hA' : value μ 1 (dt φ) Real.toNNReal U = A := by
    funext t
    exact order_one _ _ _
  refine ⟨?_,hb,?_⟩ <;> rw [hA']
  · exact ha
  exact sub_eq_zero.mp he

open NonLocalLib.Kernel.ContractiveExtension

-- Conditional auxiliary result. For the complete construction see E6EulerFull.
/-- General L¹ mild solvability and the full space-time test identity
given generation on bounded data and their strong spatial equation
on positive strips. This is not an independent proof of those inputs. -/
theorem general_data [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (_hc : 0 < c) (hm : 0 < m)
    (hcrit : m ≤ max ((finrank ℝ E:ℝ)-σ) 0 / (finrank ℝ E:ℝ))
    {T : Flow (bounded μ)} {J : Resolver μ}
    (hT : BoundedFlow (jumps μ σ c) m J T)
    (hS : ∀ v, Strong μ σ c m (fun t => (T.run t v).val))
    (f : Lp ℝ 1 μ) :
    ∃ U, Mild J f U ∧ VeryWeak μ σ c m U ∧ ∀ V, Mild J f V → V = U := by
  have hn : 0 < (finrank ℝ E:ℝ) := by
    exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hm1 := hcrit.trans ((div_le_one hn).mpr
    (max_le (sub_le_self _ hσ.1.le) hn.le))
  exact existence hσ hm hm1 hT (fun v => bounded_weak hσ hm hm1 (hS v) (hT.time v)) f

#print axioms general_data

end NonLocalLib.Application.E6BoundedTest
