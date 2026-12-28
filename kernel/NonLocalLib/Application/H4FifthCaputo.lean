module

public import NonLocalLib.Application.H4FifthCaputoScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Caputo inversion for fractional-time evolution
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
variable {β t a : ℝ}

omit [CompleteSpace E] in
theorem caputo_cont (hv : Curve v) (hβ : β ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    ContinuousAt (conv (kernel β) (profile β v)) t := by
  obtain ⟨M,_,hb⟩ := hv.bounded
  have hc : ContinuousAt (fun t => ∫ r in Ioo 0 1, capIntegrand β v t r) t := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖factor β r‖ * M)
      (Eventually.of_forall (capIntegrand_meas hv hβ))
      (Eventually.of_forall fun t => Eventually.of_forall (capIntegrand_bound hb t))
      ((factor_integrable hβ).norm.mul_const M) (Eventually.of_forall fun r => ?_)
    have h : Continuous (fun t : ℝ => v ((t-t*r)^β)) :=
      hv.cont.comp ((continuous_id.sub (continuous_id.mul continuous_const)).rpow_const
        (fun _ => Or.inr hβ.1.le))
    exact (h.const_smul _).continuousAt
  rw [ContinuousAt,caputo_scale ht]
  exact hc.congr' ((lt_mem_nhds ht).mono fun _ hs => (caputo_scale hs).symm)

theorem derivative_lap (hu : Curve u) (hv : Good v) (hd : ∀ t > 0, HasDerivAt u (v t) t)
    (ha : 0 < a) : lap a v = a • lap a u - u 0 := by
  have h₀ : lap a (prim v) = lap a (fun t => u t - u 0) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    rw [weighted,weighted,integral_derivative hu.cont hv hd ht]
  rw [lap_prim hv ha,lap_sub ha hu.good (curve_const _).good,lap_const ha] at h₀
  have H := congrArg (fun z : E => a • z) h₀
  rwa [smul_sub,smul_smul,smul_smul,mul_one_div,div_self ha.ne',one_smul,one_smul] at H

theorem caputo_symbol (hu : Curve u) (hv : Good v) (hd : ∀ t > 0, HasDerivAt u (v t) t)
    (hβ : β < 1) : symbol β (u 0) u (conv (kernel β) v) := by
  intro a ha
  rw [lap_conv (kernel_good hβ) hv ha,kernel_transform hβ ha,
    derivative_lap hu hv hd ha,smul_sub,smul_smul,Real.rpow_sub_one ha.ne',
    div_mul_cancel₀ _ ha.ne']

theorem caputo_eq {w : ℝ → E} (hu : Curve u) (hv : Curve v) (hw : Curve w)
    (hd : ∀ t > 0, HasDerivAt u (profile β v t) t) (hβ : β ∈ Ioo (0:ℝ) 1)
    (he : symbol β (u 0) u w) (ht : 0 < t) :
    conv (kernel β) (profile β v) t = w t := by
  have hi := profile_good hv hβ.1
  exact local_unique (good_conv (kernel_good hβ.2) hi) hw.good (caputo_cont hv hβ ht)
    hw.cont.continuousAt (fun _ ha => (caputo_symbol hu hi hd hβ.2 _ ha).trans
      (he _ ha).symm) ht

#print axioms caputo_eq

end NonLocalLib.Application.H4.Fifth
