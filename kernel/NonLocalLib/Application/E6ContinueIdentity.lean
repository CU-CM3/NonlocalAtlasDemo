module

public import NonLocalLib.Application.E6ContinueTest
public import NonLocalLib.Application.E6ContinueBochner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The weak identity on a positive-time slab

Move a compact C¹ test through the dual pairing and integrate its
pointwise derivative. Both terms are integrable separately. The
identity includes the boundary contributions for tests that do not
vanish on the end slices.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Conservation E6TimePairing E12Energy Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c m : ℝ} {φ : ℝ × E → ℝ}

variable {a b B : ℝ} {J : Resolver μ} {T : Flow (bounded μ)} {f : Lp ℝ 1 μ}
    {G : ℝ → Energy (jumps μ σ c)}

def Identity (μ : Measure E) (κ : Measure (E × E)) (a b : ℝ)
    (U : ℝ → Lp ℝ 1 μ) (G : ℝ → Energy κ) (φ : ℝ × E → ℝ) : Prop :=
  ∃ W : ℝ → Energy κ, (∀ t, Test κ (slice φ t) (W t)) ∧
    IntegrableOn (fun t => lin μ (dt φ t) (U t)) (Ioc a b) volume ∧
    IntegrableOn (fun t => ⟪G t,W t⟫) (Ioc a b) volume ∧
    (∫ t in Ioc a b, lin μ (dt φ t) (U t)) - (∫ t in Ioc a b, ⟪G t,W t⟫) =
      lin μ (slice φ b) (U b) - lin μ (slice φ a) (U a)

theorem integrated (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hT : BoundedFlow (jumps μ σ c) m J T) (ha : 0 < a) (hb : a ≤ b)
    (h : Strip μ (jumps μ σ c) m a (fun t => T.evolve t.toNNReal f) G B)
    (hd : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    Identity μ (jumps μ σ c) a b (fun t => T.evolve t.toNNReal f) G φ := by
  let U := fun t : ℝ => T.evolve t.toNNReal f
  have hu : Continuous U := (T.time hT.time f).comp continuous_real_toNNReal
  obtain ⟨D,hD⟩ := uniform_lift (μ := μ) hσ hc hk hd
  choose W hw hbound using hD
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuous hd.continuous
  have hB (t : ℝ) : Bounded (slice φ t) K :=
    ⟨(hw t).meas,fun x => by rw [← Real.norm_eq_abs]; exact hK (t,x)⟩
  have hd' := hd.continuous_fderiv (by norm_num)
  obtain ⟨L,hL⟩ := (hk.fderiv ℝ).exists_bound_of_continuous hd'
  have hdt (t : ℝ) : Bounded (dt φ t) (L*‖((1:ℝ),(0:E))‖) := by
    refine ⟨((hd'.comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const).measurable,?_⟩
    intro x
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ φ (t,x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hL (t,x)) (norm_nonneg _))
  have hdt' (t : ℝ) (x : E) : HasDerivAt (fun s => slice φ s x) (dt φ t x) t := by
    have hi : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((hd.differentiable (by norm_num)) (t,x)).hasFDerivAt.comp_hasDerivAt t hi
  let F := fun t => lin μ (slice φ t) (U t)
  let A := fun t => lin μ (dt φ t) (U t)
  let H := fun t => ⟪G t,W t⟫
  have hF : Continuous F := lin_continuous hu hB
    (fun _ => hd.continuous.comp (continuous_id.prodMk continuous_const))
  have hA : Continuous A := lin_continuous hu hdt
    (fun _ => (hd'.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
  have happ : E6EulerConvergence.Approx J :=
    fun u _ hε => E6EulerDense.near hσ hc hm hT.equation u hε
  have hf (t : ℝ) (ht : a < t) : HasDerivAt F (A t - H t) t := by
    have htr : E6Jump.Trace μ m (slice φ t) := by
      apply finite_power (le_add_of_nonneg_right (inv_nonneg.mpr hm.le))
        ((hd.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (E6BoundedTest.slice_support hk t)) (B := K)
      exact Eventually.of_forall (hB t).bound
    rw [sub_eq_add_neg]
    exact E6TimePairing.product hu hB hdt hdt'
      (fixed_derivative (withDensity_absolutelyContinuous _ _) hm hT happ ha h (hw t) htr ht)
  have ha' : IntegrableOn A (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (hA.intervalIntegrable _ _)
  have hh : IntegrableOn H (Ioc a b) := by
    apply (integrableOn_const (μ := volume) (C := √(‖G a‖^2) * √D)
      measure_Ioc_lt_top.ne).mono'
    · apply (hA.measurable.sub (measurable_deriv F)).aestronglyMeasurable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Pi.sub_apply,(hf t ht.1).deriv,sub_sub_cancel]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (norm_inner_le_norm (𝕜 := ℝ) (G t) (W t)).trans
      (mul_le_mul (Real.le_sqrt_of_sq_le (h.uniform ht.1.le))
        (Real.le_sqrt_of_sq_le (hbound t)) (norm_nonneg _) (Real.sqrt_nonneg _))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t => A t - H t) hb hF.continuousOn (fun t ht => hf t ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (ha'.sub hh))
  rw [intervalIntegral.integral_of_le hb,integral_sub ha' hh] at he
  exact ⟨W,hw,ha',hh,he⟩

#print axioms integrated

end NonLocalLib.Application.E6Continue
