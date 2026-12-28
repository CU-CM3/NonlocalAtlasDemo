module

public import NonLocalLib.Application.H4FifthTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Convergence of the Caputo integral under the initial growth assumption
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v d e : ℝ → E} {β a t : ℝ} {μ : ℕ → ℝ} {J : ℕ → E →L[ℝ] ℝ}

/-- The t^(β−1) majorant used for classical solutions. -/
structure Growth (β : ℝ) (d : ℝ → E) : Prop where
  cont : ∀ s > 0, ContinuousAt d s
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s > 0, ‖d s‖ ≤ M * s^(β-1)

namespace Growth

variable (h : Growth β d)
include h

omit [CompleteSpace E] in
theorem good (hβ : 0 < β) : Good d := by
  intro a ha
  obtain ⟨M,_,hb⟩ := h.bound
  have hc : ContinuousOn (weighted a d) (Ioi (0:ℝ)) :=
    fun s hs => ((continuousAt_const.mul continuousAt_id).rexp.smul
      (h.cont s hs)).continuousWithinAt
  apply ((power_integral hβ ha).mul_const M).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖weighted a d s‖ ≤ s^(β-1) * exp (-(a*s)) * M
  rw [weighted,norm_smul,Real.norm_of_nonneg (exp_pos _).le,neg_mul]
  exact (mul_le_mul_of_nonneg_left (hb s hs) (exp_pos _).le).trans_eq (by ring)

omit [CompleteSpace E] in
theorem integrable (hβ : β ∈ Ioo (0:ℝ) 1) (ht : 0 < t) :
    IntervalIntegrable (fun r => kernel β r • d (t-r)) volume 0 t := by
  obtain ⟨M,hM,hb⟩ := h.bound
  have hc : ContinuousOn (fun r => kernel β r • d (t-r)) (Ioo 0 t) := by
    intro r hr
    have hk : ContinuousAt (kernel β) r := by
      have hk' : ContinuousAt (fun s : ℝ => s^(-β) / Gamma (1-β)) r :=
        (continuousAt_id.rpow_const (Or.inl hr.1.ne')).div_const _
      exact hk'.congr ((lt_mem_nhds hr.1).mono fun s hs => by rw [kernel,ite_eq_left hs])
    exact (hk.smul ((h.cont _ (sub_pos.mpr hr.2)).comp
      (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hi := caputo_finite (curve_const (1:ℝ)) hβ ht
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hi ⊢
  apply (hi.norm.const_mul (M/β)).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr' := sub_pos.mpr hr.2
  have h₀ := hβ.1
  rw [norm_smul,profile,norm_smul,norm_smul,norm_one,mul_one,Real.norm_of_nonneg
    (by positivity : 0 ≤ β*(t-r)^(β-1))]
  exact (mul_le_mul_of_nonneg_left (hb _ hr') (norm_nonneg _)).trans_eq (by field_simp)

#print axioms integrable

end Growth
end Unique

end NonLocalLib.Application.H4.Fifth
