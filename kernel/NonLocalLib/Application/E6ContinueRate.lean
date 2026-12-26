module

public import NonLocalLib.Application.E6ContinueInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Space-time integrability of the inverse chain rule

Take the limit of the time quotients off the zero set. Their L¹
norm is bounded by the Lipschitz estimate on the trajectory. The
zero convention agrees with the derivative of each truncated inverse.
This argument needs no positivity of the solution or of the data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b t p L : ℝ}
    {Z W : X × ℝ → ℝ} {U : ℝ → Lp ℝ 1 μ}

structure Change (μ : Measure X) (a p : ℝ) (Z W : X × ℝ → ℝ)
    (U : ℝ → Lp ℝ 1 μ) : Prop where
  positive : 0 < p
  state : Measurable Z
  velocity : Measurable W
  same : ∀ t ≥ a, ∀ᵐ x ∂μ, pressure p (Z (x,t)) = U t x
  path : ∀ b ≥ a, ∀ᵐ x ∂μ,
    AbsolutelyContinuousOnInterval (fun t => Z (x,t)) a b ∧
      ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt (fun r => Z (x,r)) (W (x,t)) t

def field (p : ℝ) (Z W : X × ℝ → ℝ) (z : X × ℝ) := rate p (Z z) (W z)

def forward (p : ℝ) (Z : X × ℝ → ℝ) (n : ℕ) (z : X × ℝ) :=
  if Z z = 0 then 0 else
    (E6Dissipation.ε n)⁻¹ * (pressure p (Z (z.1,z.2+E6Dissipation.ε n)) - pressure p (Z z))

theorem Change.field_meas (h : Change μ a p Z W U) : Measurable (field p Z W) := by
  unfold field rate
  apply Measurable.ite (measurableSet_eq_fun h.state measurable_const) measurable_const
  exact (h.velocity.mul_const p).mul ((continuous_abs.measurable.comp h.state).pow_const _)

theorem Change.forward_meas (h : Change μ a p Z W U) (n : ℕ) :
    Measurable (forward p Z n) := by
  have h₀ := (pcontinuous h.positive).measurable.comp h.state
  unfold forward
  apply Measurable.ite (measurableSet_eq_fun h.state measurable_const) measurable_const
  exact (h₀.comp (measurable_fst.prodMk (measurable_snd.add_const _)) |>.sub h₀).const_mul _

theorem Change.diff [SFinite μ] (h : Change μ a p Z W U) (hb : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂μ,
      Tendsto (fun n => forward p Z n (x,t)) atTop (𝓝 (field p Z W (x,t))) := by
  let P := fun x t => Tendsto (fun n => forward p Z n (x,t)) atTop (𝓝 (field p Z W (x,t)))
  have hm : MeasurableSet {y : X × ℝ | P y.1 y.2} := by
    exact measurableSet_tendsto_fun (l := atTop) h.forward_meas h.field_meas
  refine (Measure.ae_ae_comm (p := P) hm).mp ?_
  filter_upwards [h.path b hb] with x hx
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hx.2] with t ht ht'
  have hd := ht (show t ∈ uIcc a b by rw [uIcc_of_le hb]; exact ⟨ht'.1.le,ht'.2⟩)
  by_cases he : Z (x,t) = 0
  · simp only [P,forward,field,he,rate,ite_true]
    exact tendsto_const_nhds
  have hp : Tendsto E6Dissipation.ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨E6Dissipation.ε_lim,
      Eventually.of_forall fun n => E6Dissipation.ε_pos n⟩
  have h₁ := (outside h.positive hd he).tendsto_slope_zero_right.comp hp
  simpa only [P,forward,ite_eq_right he,field,Function.comp_def,smul_eq_mul] using h₁

theorem Change.row_estimate (h : Change μ a p Z W U)
    (hl : ∀ t ≥ a, ∀ s ≥ t, ‖U s - U t‖ ≤ L*(s-t)) (ht : a ≤ t) (n : ℕ) :
    Integrable (fun x => |forward p Z n (x,t)|) μ ∧
      (∫ x, |forward p Z n (x,t)| ∂μ) ≤ L := by
  let d := E6Dissipation.ε n
  have hd : 0 < d := E6Dissipation.ε_pos n
  let F := d⁻¹ • (U (t+d) - U t)
  have hm : Measurable (fun x => |forward p Z n (x,t)|) :=
    continuous_abs.measurable.comp ((h.forward_meas n).comp measurable_prodMk_right)
  have he : ∀ᵐ x ∂μ, |forward p Z n (x,t)| ≤ ‖F x‖ := by
    filter_upwards [Lp.coeFn_smul d⁻¹ (U (t+d)-U t),Lp.coeFn_sub (U (t+d)) (U t),
      h.same t ht,h.same (t+d) (ht.trans (le_add_of_nonneg_right hd.le))] with x hm' hs hv hw
    unfold F
    rw [hm',Pi.smul_apply,smul_eq_mul,hs,Pi.sub_apply,forward]
    split_ifs
    · rw [abs_zero]; exact norm_nonneg _
    change |d⁻¹*(pressure p (Z (x,t+d))-pressure p (Z (x,t)))| ≤ _
    rw [hw,hv,Real.norm_eq_abs]
  have hi := (L1.integrable_coeFn F).norm
  have hv : Integrable (fun x => |forward p Z n (x,t)|) μ := hi.mono'
    hm.aestronglyMeasurable (he.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_abs]
      exact hx)
  refine ⟨hv,(integral_mono_ae hv hi he).trans ?_⟩
  rw [← L1.norm_eq_integral_norm]
  unfold F
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd]
  simpa only [add_sub_cancel_left,mul_comm] using hl t ht (t+d) (le_add_of_nonneg_right hd.le)

theorem Change.estimate [SFinite μ] (h : Change μ a p Z W U) (hb : a ≤ b)
    (hl : ∀ t ≥ a, ∀ s ≥ t, ‖U s - U t‖ ≤ L*(s-t)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      Integrable (fun x => field p Z W (x,t)) μ ∧
      (∫ x, |field p Z W (x,t)| ∂μ) ≤ L := by
  filter_upwards [h.diff hb,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have h₁ := h.row_estimate hl ht'.1.le
  have hm : Measurable (fun x => field p Z W (x,t)) := h.field_meas.comp measurable_prodMk_right
  obtain ⟨hi,he⟩ := bounded_ae (fun n => (h₁ n).1) (fun _ _ => abs_nonneg _)
    (fun n => (h₁ n).2) tendsto_const_nhds (continuous_abs.measurable.comp hm) (ht.mono fun _ h => h.abs)
  refine ⟨(integrable_norm_iff hm.aestronglyMeasurable).mp ?_,he⟩
  simpa only [Function.comp_def,Real.norm_eq_abs] using hi

#print axioms Change.estimate

end NonLocalLib.Application.E6Continue
