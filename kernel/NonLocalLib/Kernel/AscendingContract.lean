module

public import NonLocalLib.Kernel.BochnerPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.AscendingPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Contraction for the dissipative sign
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Ascending

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → H} {T a b h : ℝ}

omit [CompleteSpace H] in
theorem contract (ha : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hd : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt u (v t) t ∧ ⟪u t,v t⟫ ≤ 0) :
    ‖u b‖ ≤ ‖u a‖ := by
  have hc : AbsolutelyContinuousOnInterval (fun t => ‖u t‖) a b :=
    LipschitzWith.id.norm.comp_absolutelyContinuousOnInterval hu
  have hr : AbsolutelyContinuousOnInterval (fun t => ‖u t‖^2) a b := by
    simp only [sq]
    exact hc.mul hc
  have hδ : 0 ≤ ∫ t in a..b, -deriv (fun s => ‖u s‖^2) t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict ha
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hd] with t ht h
    rw [Pi.zero_apply,(ht h).1.norm_sq.deriv]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ht h).2)
  rw [intervalIntegral.integral_neg,hr.integral_deriv_eq_sub,neg_sub] at hδ
  exact le_of_sq_le_sq (sub_nonneg.mp hδ) (norm_nonneg _)

theorem uniqueness {w z : ℝ → H} (hu : Path T u v) (hw : Path T w z)
    (h0 : u 0 = w 0)
    (hm : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → ⟪u t-w t,v t-z t⟫ ≤ 0) :
    EqOn u w (Icc 0 T) := by
  intro s hs
  have hc : AbsolutelyContinuousOnInterval u 0 s := by
    simpa using hu.translate hs.1 (h := 0) (by simp) (by simpa using hs.2)
  have hc' : AbsolutelyContinuousOnInterval w 0 s := by
    simpa using hw.translate hs.1 (h := 0) (by simp) (by simpa using hs.2)
  have hh : ‖u s-w s‖ ≤ ‖u 0-w 0‖ := by
    apply contract (u := fun t => u t-w t) (v := fun t => v t-z t) hs.1 (hc.sub hc')
    filter_upwards [hu.derivative,hw.derivative,hm,
      Ioo_ae_eq_Icc (μ := volume) (a := 0) (b := T)] with t h₁ h₂ h₃ he ht
    have hi : t ∈ Ioo 0 T := by
      rw [he]
      exact ⟨ht.1,ht.2.trans hs.2⟩
    exact ⟨(h₁ hi).sub (h₂ hi),h₃ hi⟩
  rw [h0,sub_self,norm_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

end NonLocalLib.Kernel.Ascending
