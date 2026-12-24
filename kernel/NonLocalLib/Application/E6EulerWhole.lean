module

public import NonLocalLib.Application.E6EulerWeakStep
public import NonLocalLib.Application.E6EulerSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Deriving (8.8) directly from the Euler scheme

The pairing against a fixed smooth test is differentiable, by the
step identity and the scalar observable argument. Moving the test
then gives the spacetime identity. This avoids invoking a strong
solution on a positive strip or any separate generation theorem.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerWhole
open MeasureTheory Real Set Filter Topology Module
open NonLocalLib.Kernel.ImplicitFlow E12Energy E6Conservation E6Mild E6MildTests
open E6TimePairing E6BoundedTest NonLocalLib.Kernel.ContractiveExtension
open scoped NNReal ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {m σ c t M L : ℝ} {ψ : E → ℝ}

theorem fixed [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hm : 0 < m) (hm1 : m ≤ 1) {J : Resolver μ} {T : Flow (bounded μ)}
    (hT : BoundedFlow (jumps μ σ c) m J T) (v : bounded μ)
    (ht : 0 < t) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hB : Bounded ψ M)
    (hI : Profile μ (E6Conservation.image μ (exponent E σ) c ψ) L) :
    HasDerivAt (fun s => lin μ ψ (lift (fun r => (T.run r v).val) s))
      (-dual μ m (E6Conservation.image μ (exponent E σ) c ψ)
        (lift (fun r => (T.run r v).val) t)) t := by
  let F := lin μ ψ
  let H := fun u => -dual μ m (E6Conservation.image μ (exponent E σ) c ψ) u
  have hH : Continuous H := (dual_continuous hI hm hm1).neg
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have he : Tendsto (fun v => dist v u) (𝓝 u) (𝓝 0) := by
      simpa only [id_eq,dist_self] using
        ((continuous_id.dist continuous_const).tendsto u :
          Tendsto (fun v => dist v u) (𝓝 u) (𝓝 (dist u u)))
    have hh := he.mul_const M
    rw [zero_mul] at hh
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun y => by rw [Real.dist_eq]; exact hB.estimate _ _) hh
  have hd : E6EulerConvergence.Approx J :=
    fun f _ hε => E6EulerDense.near hσ hc hm hT.equation f hε
  have he : E6EulerSlope.Balance J F H := by
    intro h hh f
    unfold F H
    rw [E6EulerWeakStep.identity_step hσ hc hm hT.equation hh hψ hk,neg_mul,mul_neg]
  exact E6EulerSlope.derivative hT hm hd hF hH he v ht

theorem bounded_weak [Nontrivial E] (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hm1 : m ≤ 1) (hc₀ : 0 < c)
    {J : Resolver μ} {T : Flow (bounded μ)} (hs₀ : BoundedFlow (jumps μ σ c) m J T)
    (v : bounded μ) :
    VeryWeak μ σ c m (fun t => (T.run t v).val) := by
  let U := fun t => (T.run t v).val
  have hT : Continuous U := hs₀.time v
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
      (fixed hσ hc₀ hm hm1 hs₀ v ht' hc' (slice_support hk t) (hB t) (hM t))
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


#print axioms E6EulerWhole.bounded_weak

end NonLocalLib.Application.E6EulerWhole
