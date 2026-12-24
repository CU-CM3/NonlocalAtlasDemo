module

public import NonLocalLib.Application.T2Gain
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# T2 · Contraction without a bound growing like exp(t/δ)

Separate the loss scalar from the bounded gain. Duhamel's formula
then controls the full trajectory by the local translation residual.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind
open scoped Interval
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.Semigroup

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {t T B : ℝ}

lemma integrating_factor (μ : Measure ℝ) [IsFiniteMeasure μ] (u : X) (ht : 0 ≤ t) :
    prop (generator μ) t u = Real.exp (-(mass μ * t)) • prop (gain μ) t u := by
  let y := fun s => Real.exp (-(mass μ * s)) • evolve (gain μ) u s
  have init : y 0 = u := by simp [y]
  have d (s : ℝ) : HasDerivAt y (generator μ (y s)) s := by
    have he := (((hasDerivAt_id' s).const_mul (mass μ)).neg.exp)
    rw [mul_one] at he
    have H := he.smul (derivative (gain μ) u s)
    convert H using 1
    change gain μ (y s) - mass μ • y s =
      Real.exp (-(mass μ * s)) • (gain μ) (evolve (gain μ) u s) +
        (Real.exp (-(mass μ * s)) * -mass μ) • evolve (gain μ) u s
    unfold y
    rw [map_smul]
    module
  have eq : Mild (generator μ) u y := by
    have hc : Continuous y := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
    refine ⟨hc.continuousOn,?_⟩
    intro s _
    have z := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := y) (f' := fun s => generator μ (y s)) (a := (0:ℝ)) (b := s)
      (fun r _ => d r) (((generator μ).continuous.comp hc).intervalIntegrable 0 s)
    rw [z,init,add_comm,sub_add_cancel]
  exact (eq.unique (show t ∈ Ici 0 from ht)).symm

theorem contraction (μ : Measure ℝ) [IsFiniteMeasure μ] (u : X) (ht : 0 ≤ t) :
    ‖prop (generator μ) t u‖ ≤ ‖u‖ := by
  rw [integrating_factor μ u ht,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (prop_bound (norm_gain μ) ht u)
    (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem residual {v d : ℝ → X} (hv : ∀ s, HasDerivAt v (d s) s) (hd : Continuous d)
    (ht : 0 ≤ t) (e : ∀ r ∈ Icc 0 t, ‖generator μ (v r) - d r‖ ≤ B) :
    ‖prop (generator μ) t (v 0) - v t‖ ≤ t * B := by
  let b := fun r => d r - generator μ (v r)
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt
  have hb : ContinuousOn b (Icc 0 t) := (hd.sub ((generator μ).continuous.comp hc)).continuousOn
  have s : Solves (generator μ) b (v 0) t v := by
    refine ⟨rfl,fun r _ => ?_⟩
    unfold b
    rw [add_comm,sub_add_cancel]
    exact (hv r).hasDerivWithinAt
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have val := (s.eq_response hb ht').trans (duhamel (generator μ) hb _ ht')
  rw [val,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
  have est (r) (hr : r ∈ Ι (0:ℝ) t) : ‖prop (generator μ) (t-r) (b r)‖ ≤ B := by
    rw [uIoc_of_le ht] at hr
    apply (contraction μ _ (sub_nonneg.mpr hr.2)).trans
    rw [show b r = d r - generator μ (v r) from rfl,norm_sub_rev]
    exact e r ⟨hr.1.le,hr.2⟩
  have z := intervalIntegral.norm_integral_le_of_norm_le_const est
  simpa only [sub_zero,abs_of_nonneg ht,mul_comm] using z

end NonLocalLib.Application.T2.Upwind
