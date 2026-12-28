module

public import NonLocalLib.Application.H4FifthGamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Laplace inversion at a positive time and an integrable initial singularity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}
variable {t a β : ℝ}

/-- Unlike global continuous inversion, this also handles a derivative
with the integrable growth t^(β−1) at the initial time. -/
theorem local_unique (hu : Good u) (hv : Good v)
    (hc : ContinuousAt u t) (hd : ContinuousAt v t)
    (h : ∀ a > 0, lap a u = lap a v) (ht : 0 < t) : u t = v t := by
  have H : Vanish (fun t => u t-v t) :=
    ⟨hu.sub hv,fun a ha => by rw [lap_sub ha hu hv,h a ha,sub_self]⟩
  have hi := H.1 1 zero_lt_one
  have hm : ContinuousAt (weighted 1 (fun t => u t-v t)) t :=
    (continuousAt_const.mul continuousAt_id).rexp.smul (hc.sub hd)
  have hh : IntervalIntegrable (weighted 1 (fun t => u t-v t)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (hi.mono_set Ioc_subset_Ioi_self)
  have h' := intervalIntegral.integral_hasDerivAt_right hh
    ⟨Ioi 0,Ioi_mem_nhds ht,hi.aestronglyMeasurable⟩ hm
  have eq : (fun y => ∫ x in (0:ℝ)..y, weighted 1 (fun t => u t-v t) x) =ᶠ[𝓝 t]
      fun _ => 0 := (lt_mem_nhds ht).mono fun _ hy => H.initial hy
  have hz := h'.unique ((hasDerivAt_const t (0:E)).congr_of_eventuallyEq eq)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne')

omit [CompleteSpace E] in
theorem finite_interval (hv : Good v) (t : ℝ) : IntegrableOn v (Ioc 0 t) := by
  have hi : IntegrableOn (weighted 1 v) (Ioc 0 t) :=
    (hv _ zero_lt_one).mono_set Ioc_subset_Ioi_self
  have he : v = fun r => Real.exp r • weighted 1 v r := by
    ext r
    rw [weighted,smul_smul,← Real.exp_add,show r + -1*r = 0 by ring,Real.exp_zero,one_smul]
  rw [he]
  apply (hi.norm.const_mul (Real.exp t)).mono'
    (Real.continuous_exp.aestronglyMeasurable.smul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  change ‖Real.exp r • weighted 1 v r‖ ≤ Real.exp t * ‖weighted 1 v r‖
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr.2) (norm_nonneg _)

theorem integral_derivative (hu : Continuous u) (hv : Good v)
    (hd : ∀ t > 0, HasDerivAt u (v t) t) (ht : 0 < t) : prim v t = u t - u 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le hu.continuousOn
    (fun s hs => (hd s hs.1).hasDerivWithinAt)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (finite_interval hv t)

#print axioms local_unique

end NonLocalLib.Application.H4.Fifth
