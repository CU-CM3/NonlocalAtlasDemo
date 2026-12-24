module

public import NonLocalLib.Application.E6EulerCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Consistency of one resolvent step

The strictly monotone defect of the step is tested against a finite
energy approximation of the input pressure. Its upper bound depends on
the trace norm of the error and the step size times the energy of the
approximant. No finite energy assumption on the input is necessary.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerDefect
open MeasureTheory Real Filter Topology E6StepMoment
open E5Tests NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m h B : ℝ} {q : ℝ≥0∞} {f u w : X → ℝ} {G W : Energy κ}

def loss (m : ℝ) (u f : X → ℝ) (x : X) :=
  (u x - f x)*(pressure m (u x)-pressure m (f x))

omit [MeasurableSpace X] in
theorem nn (hm : 0 < m) (u f : X → ℝ) (x : X) : 0 ≤ loss m u f x :=
  E6Dissipation.product_pos (monotone_id) (pressure_strict hm).monotone _ _

theorem trace_power (hm : 0 < m) (hf : Integrable f μ) (hb : Cap μ f B) :
    E6Jump.Trace μ m (pressure m ∘ f) := by
  have he : m*E6Jump.q m = m+1 := by
    rw [E6Jump.q,mul_add,mul_one,mul_inv_cancel₀ hm.ne']
  unfold E6Jump.Trace
  simp only [Function.comp_apply,E6Dissipation.size hm,← rpow_mul (abs_nonneg _),he]
  exact finite_power (le_add_of_nonneg_left hm.le) hf hb

variable [Fact (1 ≤ q)]

theorem bound_pair (hp : E1Best.Power (E6Jump.q m) q) (hf : Integrable f μ)
    (hb : Cap μ f B) {v : Lp ℝ q μ} (hv : (v : X → ℝ) =ᵐ[μ] w) :
    Integrable (fun x => f x*w x) μ ∧
    ‖dual μ f w‖ ≤ ((∫ x, |f x| ∂μ) + B)*‖v‖ := by
  have he : (fun x => f x*v x) =ᵐ[μ] (fun x => f x*w x) :=
    hv.mono fun x hx => congrArg ((f x) * ·) hx
  refine ⟨(E6Functional.weak_bound hp hf hb v).1.congr he,?_⟩
  obtain ⟨L,hL⟩ := E6Functional.source hp hf hb
  rw [dual,← integral_congr_ae he,← hL]
  rcases eq_or_ne v 0 with h|h
  · simp [h]
  have hw := norm_pos_iff.mpr h
  have ht := (E6Functional.weak_bound hp hf hb (‖v‖⁻¹ • v)).2
  rw [← hL,map_smul,norm_smul,norm_inv,norm_norm,norm_smul,norm_inv,norm_norm,
    inv_mul_cancel₀ hw.ne',one_rpow,mul_one,inv_mul_le_iff₀ hw,mul_comm] at ht
  exact ht

theorem small_pair (hp : E1Best.Power (E6Jump.q m) q) (hm : 0 < m)
    (hh : 0 < h) (hB : 0 < B) (hf : Integrable f μ) (hb : Cap μ f B)
    (hu : E6TraceStep.Raw μ κ m h u f G) (hw : Lift κ w W)
    (hi : E6Jump.Trace μ m w) {v : Lp ℝ q μ}
    (hv : (v : X → ℝ) =ᵐ[μ] (fun x => w x-pressure m (f x))) :
    Integrable (loss m u f) μ ∧
      (∫ x, loss m u f x ∂μ) ≤ h*‖W‖^2 + 2*((∫ x, |f x| ∂μ) + B)*‖v‖ := by
  have hs := E6TraceStep.finite hu hm hh hf
  have ha := E6Elliptic.maximum hm hh hB hs hu.meas hf hb
  have hm₁ : (∫ x, |u x| ∂μ) ≤ ∫ x, |f x| ∂μ := by
    simpa only [mass,rpow_one] using step_one hs hf hm hh
  let z := fun x => pressure m (u x) - w x
  have hz : Lift κ z (G-W) := by
    refine ⟨hu.power.meas.sub hw.meas,?_⟩
    filter_upwards [hu.power.rep, hw.rep, Lp.coeFn_sub G W] with x hu₁ hw₁ hh₁
    rw [hh₁,Pi.sub_apply,hu₁,hw₁]
    simp only [inc,z,Function.comp_apply]
    ring
  have hzi : E6Jump.Trace μ m z := hu.trace.subtract hi hm hu.power.meas hw.meas
  have hq : MemLp z q μ := (hp.mem hz.meas).mp hzi
  have he := hu.equation _ _ hz hzi
  rw [real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq] at he
  have he₁ : dual μ u z - dual μ f z ≤ h*‖W‖^2 := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left
      (show ⟪G,W⟫ ≤ ‖G‖^2+‖W‖^2 by
        nlinarith [(le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm G W)),sq_nonneg (‖G‖-‖W‖),sq_nonneg ‖G‖,sq_nonneg ‖W‖])
      hh.le]
  let e := fun x => w x-pressure m (f x)
  obtain ⟨hue,hu'⟩ := bound_pair hp hs.finite ha hv
  obtain ⟨hfe,hf'⟩ := bound_pair hp hf hb hv
  have he₂ : dual μ u e - dual μ f e ≤ 2*((∫ x, |f x| ∂μ)+B)*‖v‖ := by
    have h₁ := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le hu')
    have h₂ := (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le hf')
    unfold e
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hm₁ (norm_nonneg v)]
  have huz := (bound_pair hp hs.finite ha hq.coeFn_toLp).1
  have hfz := (bound_pair hp hf hb hq.coeFn_toLp).1
  have h : loss m u f = (fun x => u x*z x) - (fun x => f x*z x) +
      ((fun x => u x*e x) - (fun x => f x*e x)) := by
    funext x
    simp only [loss,Pi.add_apply,Pi.sub_apply,z,e]
    ring
  rw [h]
  refine ⟨(huz.sub hfz).add (hue.sub hfe),?_⟩
  rw [integral_add' (huz.sub hfz) (hue.sub hfe),integral_sub' huz hfz,integral_sub' hue hfe]
  exact add_le_add he₁ he₂

#print axioms small_pair

end NonLocalLib.Application.E6EulerDefect
