module

public import NonLocalLib.Application.E6ColumnMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Positive-frequency continuity of the scaled modes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Column

open E5Harmonic
open scoped ContDiff ComplexConjugate

variable {σ τ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {hτ : τ ∈ Ioo (0:ℝ) 2}
    {u v : ℝ → ℝ} {p q : Height}

theorem voice_cont (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (ha : 0 < a) :
    ContinuousAt (voice hσ p) a := by
  have h₁ : ContinuousAt (fun r => ‖voice hσ p r‖^2) a := by
    have h : Continuous (fun r : ℝ =>
        r^2 * moment σ p.val p.val + moment σ (deriv p.val) (deriv p.val)) :=
      ((continuous_id.pow 2).mul continuous_const).add continuous_const
    apply h.continuousAt.congr
    filter_upwards [lt_mem_nhds ha] with r hr
    exact (square hσ p hr).symm
  have h₂ : ContinuousAt (fun r => ⟪voice hσ p r,voice hσ p a⟫) a := by
    change ContinuousAt (fun r => ⟪voice hσ p r,Real.sqrt (a^σ) • column hσ (dilation a⁻¹ p)⟫) a
    simp only [real_inner_smul_right]
    exact continuousAt_const.mul (mixed_continuous hσ p _ ha)
  have h₃ : ContinuousAt (fun r => ‖voice hσ p r - voice hσ p a‖^2) a := by
    simp only [norm_sub_sq_real]
    exact (h₁.sub (continuousAt_const.mul h₂)).add continuousAt_const
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,
    zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero] using h₃.sqrt.tendsto

theorem column_cont (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (ha : 0 < a) :
    ContinuousAt (fun r => column hσ (dilation r p)) a := by
  have hi := continuousAt_id.inv₀ ha.ne'
  have hp := (voice_cont hσ p (inv_pos.mpr ha)).comp hi
  have hq : ContinuousAt (fun r : ℝ => Real.sqrt ((r⁻¹)^σ)) a :=
    (continuous_rpow_const hσ.1.le).sqrt.continuousAt.comp hi
  have hn : Real.sqrt ((a⁻¹)^σ) ≠ 0 := by positivity
  apply ((hq.inv₀ hn).smul hp).congr
  filter_upwards [lt_mem_nhds ha] with r hr
  change (Real.sqrt ((r⁻¹)^σ))⁻¹ • voice hσ p r⁻¹ = _
  rw [voice,inv_inv]
  rw [inv_smul_smul₀ (by positivity)]

theorem by_val {p q : Height} (h : p.val = q.val) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem compose (p : Height) (ha : 0 < a) (hb : 0 < b) :
    dilation a (dilation b p) = dilation (b*a) p := by
  have h : (dilation a (dilation b p)).val = (dilation (b*a) p).val := by
    simp only [dilated ha,dilated hb,dilated (mul_pos hb ha),mul_assoc]
  exact by_val h

theorem aligned (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (ha : 0 < a) :
    Tendsto (fun r => voice hσ (dilation r p) a) (𝓝 a)
      (𝓝 (Real.sqrt (a^σ) • column hσ p)) := by
  have h : Tendsto (fun r => r*a⁻¹) (𝓝 a) (𝓝 1) := by
    simpa only [id_eq,mul_inv_cancel₀ ha.ne'] using (tendsto_id (x := 𝓝 a)).mul_const a⁻¹
  have he : dilation 1 p = p := by
    apply by_val
    simp only [dilated zero_lt_one,one_mul]
  have hc := (column_cont hσ p zero_lt_one).tendsto.comp h
  rw [he] at hc
  apply (hc.const_smul (Real.sqrt (a^σ))).congr'
  filter_upwards [lt_mem_nhds ha] with r hr
  rw [voice,compose p (inv_pos.mpr ha) hr]
  rfl

#print axioms aligned

end Column

end NonLocalLib.Application.E6Continue
