module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Uniform first and second differences of a smooth cutoff
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : E → ℝ} {A : ℝ}


def scale (z : E) : ℝ := min ‖z‖ 1

omit [InnerProductSpace ℝ E] in
theorem scale_nn (z : E) : 0 ≤ scale z := le_min (norm_nonneg _) zero_le_one

structure Cut (η : E → ℝ) (A : ℝ) : Prop where
  cont : Continuous η
  pos : 0 < A
  bound : ∀ x, |η x| ≤ A
  first : ∀ x z, |η (x+z)-η x| ≤ A * scale z
  second : ∀ x z, |(η (x+z)-η x)+(η (x+ -z)-η x)| ≤ A * scale z^2

theorem second_order (hd : Differentiable ℝ η) {L : ℝ≥0}
    (hl : LipschitzWith L (fderiv ℝ η)) (x z : E) :
    |(η (x+z)-η x)+(η (x+ -z)-η x)| ≤ L * ‖z‖^2 := by
  let g : E → ℝ := fun y => η (y+z) - η y
  have hg : LipschitzWith (L * ‖z‖₊) g := by
    have h : Differentiable ℝ (fun y => η (y+z)) :=
      hd.comp (differentiable_id.add_const z)
    apply lipschitzWith_of_nnNorm_fderiv_le (h.sub hd)
    intro y
    rw [fderiv_sub (h y) (hd y),fderiv_comp_add_right]
    exact_mod_cast (show ‖fderiv ℝ η (y+z) - fderiv ℝ η y‖ ≤ L * ‖z‖ by
      simpa using hl.norm_sub_le (y+z) y)
  have hc := hg.norm_sub_le x (x+ -z)
  simp only [g,add_assoc,neg_add_cancel,add_zero,Real.norm_eq_abs,NNReal.coe_mul,coe_nnNorm] at hc
  rw [show x-(x+ -z) = z by abel,show η (x+z) - η x - (η x - η (x+ -z)) =
    (η (x+z)-η x)+(η (x+ -z)-η x) by ring] at hc
  simpa only [sq,mul_assoc] using hc

theorem of_smooth (hd : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) :
    ∃ A : ℝ, Cut η A := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hd.continuous
  have hm := (norm_nonneg _).trans (hM 0)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hd (by simp)
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hk.fderiv ℝ)
    (hd.fderiv_right (m := 1) (by simp)) one_ne_zero
  let A : ℝ := 1 + 4*M + L + D
  have hA : 4*M ≤ A := by unfold A; linarith [L.coe_nonneg,D.coe_nonneg]
  have hx (x z : E) : |η (x+z)-η x| ≤ 2*M := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (by linarith [hM (x+z),hM x])
  refine ⟨A,hd.continuous,by unfold A; positivity,fun x => ?_,fun x z => ?_,fun x z => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hM x).trans (by linarith)
  · rcases le_total ‖z‖ 1 with h|h
    · rw [scale,min_eq_left h,← Real.norm_eq_abs]
      have hl := hL.norm_sub_le (x+z) x
      rw [add_sub_cancel_left] at hl
      exact hl.trans (mul_le_mul_of_nonneg_right (by unfold A; linarith [D.coe_nonneg]) (norm_nonneg _))
    rw [scale,min_eq_right h,mul_one]
    exact (hx x z).trans (by linarith)
  · rcases le_total ‖z‖ 1 with h|h
    · rw [scale,min_eq_left h]
      exact (second_order (hd.differentiable (by simp)) hD x z).trans
        (mul_le_mul_of_nonneg_right (by unfold A; linarith [L.coe_nonneg]) (sq_nonneg _))
    rw [scale,min_eq_right h,one_pow,mul_one]
    exact (abs_add_le _ _).trans (by linarith [hx x z,hx x (-z)])

end NonLocalLib.Application.C7.Interior
