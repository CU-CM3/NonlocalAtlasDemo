module

public import NonLocalLib.Application.A7ThresholdFit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Choosing the coefficient by the intermediate value theorem
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

theorem variance_half : variance (1/2) ≤ 8*V/27 := by
  have hn : (0:ℝ) ≤ 1/2 := by norm_num
  obtain ⟨hi,he⟩ := error_identity hn (1/3)
  obtain ⟨hj,hf⟩ := error_identity (le_refl (0:ℝ)) (1/3)
  rw [variance_zero.1,variance_zero.2,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at hf
  have h : (∫ x, error (1/2) (1/3) x ∂μ) ≤
      ∫ x, 2/3 * error 0 (1/3) x ∂μ := by
    apply integral_mono_ae hi (hj.const_mul _)
    filter_upwards [regular] with x hx
    have := hx.1
    unfold error D
    rw [add_zero]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (q x - 1/3)) (sub_nonneg.mpr hx.2.le)]
  rw [he,integral_const_mul,hf] at h
  linarith [mul_nonneg (sq_nonneg (1/3-offset (1/2))) (I_pos 0 hn).le]

structure Tuned (a : ℝ) : Prop where
  pos : 0 < a
  upper : a ≤ 1/2
  exact_fit : variance a = 5*V/14

theorem root : ∃ a, Tuned a := by
  have hv := vol_pos
  have h₀ : 5*V/14 < variance 0 := by rw [variance_zero.1]; linarith
  have h₁ : variance (1/2) < 5*V/14 := by linarith [variance_half]
  obtain ⟨a,⟨ha,hb⟩,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2)
    variance_cont ⟨h₁.le,h₀.le⟩
  exact ⟨a,ha.lt_of_ne (fun hz => h₀.ne (he.symm.trans (congrArg variance hz.symm))),hb,he⟩

theorem Tuned.offset_pos {a : ℝ} (h : Tuned a) : 0 < offset a :=
  div_pos (I_pos _ h.pos.le) (I_pos _ h.pos.le)

end NonLocalLib.Application.A7.Threshold
