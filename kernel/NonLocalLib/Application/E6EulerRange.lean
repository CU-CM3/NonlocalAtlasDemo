module

public import NonLocalLib.Application.E6EulerDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Density of the range by an L¹ defect estimate

Trace approximation gives a sequence of stationary outputs with
vanishing monotonicity defect. Strict monotonicity gives pointwise
convergence on a subsequence. The L¹ bound on each stationary output
then upgrades this to global L¹ convergence without assuming tightness.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerRange
open MeasureTheory Real Filter Set Topology E6Mild E6MildTests E6StepMoment
open E5Tests E6EulerDefect NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {σ c m ε B : ℝ} {J : Resolver μ}

theorem approx (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hJ : Stationary μ (jumps μ σ c) m J)
    (f : bounded μ) (hB : 0 < B) (hb : Cap μ f.val B) (hε : 0 < ε) :
    ∃ h > (0:ℝ), Integrable (loss m (J h f).val f.val) μ ∧
      (∫ x, loss m (J h f).val f.val x ∂μ) ≤ (1+2*((∫ x, |f.val x| ∂μ)+B))*ε := by
  let p := E6Jump.q m
  let q := ENNReal.ofReal p
  have hp' : 1 < p := lt_add_of_pos_right _ (inv_pos.mpr hm)
  have hp : E1Best.Power p q :=
    ⟨hp',ENNReal.toReal_ofReal (zero_lt_one.trans hp').le⟩
  let _ : Fact (1 ≤ q) :=
    ⟨by simpa only [q,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp'.le⟩
  have hf := L1.integrable_coeFn f.val
  let F := pressure m ∘ (f.val : E → ℝ)
  have hF : Measurable F := by
    have h₁ := (Lp.stronglyMeasurable f.val).measurable
    unfold F pressure
    fun_prop
  have hv : MemLp F q μ := (hp.mem hF).mp (trace_power hm hf hb)
  obtain ⟨v,he,⟨w,hw,hk,hd⟩⟩ := Metric.dense_iff.mp
    (Lp.dense_hasCompactSupport_contDiff hp.finite) (hv.toLp F) ε hε
  obtain ⟨W,hW⟩ := E6EulerCore.smooth (μ := μ) hσ hc hk hd
  have hi : E6Jump.Trace μ m w :=
    (hp.mem hW.meas).mpr ((Lp.memLp v).ae_eq hw)
  let h := ε/(1+‖W‖^2)
  have hh : 0 < h := by unfold h; positivity
  have h₀ : h*(1+‖W‖^2) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨u,G,hu⟩ := E6TraceStep.minimize (withDensity_absolutelyContinuous _ _ :
    jumps μ σ c ≪ μ.prod μ) hm hh hf hb
  obtain ⟨H,hH⟩ := hJ h hh f
  have heq := E6Elliptic.unique hm hh hf (E6TraceStep.finite hu hm hh hf) hH
  have heq' : loss m u f.val =ᵐ[μ] loss m (J h f).val f.val := by
    filter_upwards [heq] with x hx
    simp only [loss,hx]
  have hv' : ((v - hv.toLp F : Lp ℝ q μ) : E → ℝ) =ᵐ[μ]
      (fun x => w x - pressure m (f.val x)) := by
    filter_upwards [hw,hv.coeFn_toLp,Lp.coeFn_sub v (hv.toLp F)] with x hx hy hz
    rw [hz,Pi.sub_apply,hx,hy]
    rfl
  obtain ⟨h₁,h₂⟩ := small_pair hp hm hh hB hf hb hu hW hi hv'
  refine ⟨h,hh,h₁.congr heq',?_⟩
  rw [← integral_congr_ae heq']
  rw [Metric.mem_ball,dist_eq_norm] at he
  have hn : 0 ≤ ∫ x, |f.val x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  apply h₂.trans
  rw [add_mul,one_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hh.le).trans_eq h₀)
    (mul_le_mul_of_nonneg_left he.le (by positivity))

theorem point {u : ℕ → ℝ} {x : ℝ} (hm : 0 < m)
    (he : Tendsto (fun n => (u n-x)*(pressure m (u n)-pressure m x)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hp := pressure_strict hm
  have h₁ := hp (show x < x+δ from lt_add_of_pos_right _ hδ)
  have h₂ := hp (show x-δ < x from sub_lt_self _ hδ)
  filter_upwards [he.eventually (gt_mem_nhds (mul_pos hδ (sub_pos.mpr h₁))),
    he.eventually (gt_mem_nhds (mul_pos hδ (sub_pos.mpr h₂)))] with n hn hn'
  rw [Real.dist_eq,abs_lt]
  constructor
  · by_contra! hh
    apply hn'.not_ge
    rw [show (u n-x)*(pressure m (u n)-pressure m x) =
      (x-u n)*(pressure m x-pressure m (u n)) by ring]
    exact mul_le_mul (by linarith only [hh])
      (sub_le_sub_left (hp.monotone (by linarith only [hh] : u n ≤ x-δ)) _)
      (sub_nonneg.mpr h₂.le) (by linarith only [hh,hδ])
  by_contra! hh
  apply hn.not_ge
  exact mul_le_mul hh
    (sub_le_sub_right (hp.monotone (by linarith only [hh] : x+δ ≤ u n)) _)
    (sub_nonneg.mpr h₁.le) (hδ.le.trans hh)

#print axioms approx
#print axioms point

end NonLocalLib.Application.E6EulerRange
