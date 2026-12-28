module

public import NonLocalLib.Application.H7FifthHistory
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Leading coefficient and tail of the L1 weights

Use the weights in (1.3) without any change of normalization.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Comparison

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Application.H7Continue NonLocalLib.Application.H7.Fifth Real Finset

variable {α : ℝ}

theorem gamma_inside (ha : 0 < α) (hb : α < 1) : Gamma (2-α) < 1 := by
  have hc := Gamma_three_div_two_lt_one
  have h : 0 < 3/(2:ℝ) := by norm_num
  rcases le_total α (1/2:ℝ) with hα | hα
  · have hv := convexOn_Gamma.2 (mem_Ioi.mpr h) (mem_Ioi.mpr two_pos)
      (show 0 ≤ 2*α by positivity) (show 0 ≤ 1-2*α by linarith) (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,Gamma_two,
        show 2*α*(3/2) + (1-2*α)*2 = 2-α by ring] at hv
    exact hv.trans_lt (by nlinarith)
  · have hv := convexOn_Gamma.2 (mem_Ioi.mpr h) (mem_Ioi.mpr one_pos)
      (show 0 ≤ 2*(1-α) by linarith) (show 0 ≤ 2*α-1 by linarith) (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,Gamma_one,
        show 2*(1-α)*(3/2) + (2*α-1)*1 = 2-α by ring] at hv
    exact hv.trans_lt (by nlinarith)

theorem leading_gt_one (ha : 0 < α) (hb : α < 1) : 1 < b α 0 := by
  have hd := Gamma_pos_of_pos (show 0 < 2-α by linarith)
  rw [b,Nat.cast_zero,zero_add,Real.one_rpow,Real.zero_rpow (sub_pos.mpr hb).ne',
    sub_zero,lt_div_iff₀ hd,one_mul]
  exact gamma_inside ha hb

theorem weights (ha : 0 < α) (hb : α < 1) :
    (∀ n, 0 < b α n) ∧ Antitone (b α) ∧ ∃ m : ℕ, 0 < m ∧ 1 < b α 0 - b α m := by
  have hp := Gamma_pos_of_pos (sub_pos.mpr hb)
  refine ⟨fun n => ?_,fun i j e => ?_,?_⟩
  · apply (mul_pos_iff_of_pos_left hp).mp
    rw [mass_b hb]
    exact pos_W ha hb n
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [mass_b hb,mass_b hb]
    exact anti_W ha hb e
  · have ht := (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨m,hm,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (ht.eventually (gt_mem_nhds (mul_pos hp (sub_pos.mpr (leading_gt_one ha hb)))))).exists
    refine ⟨m,hm,?_⟩
    have hi : b α m < b α 0 - 1 := by
      apply (mul_lt_mul_iff_right₀ hp).mp
      rw [mass_b hb]
      exact (upper_W ha hb hm).trans_lt hl
    linarith

#print axioms leading_gt_one
#print axioms weights

end NonLocalLib.Application.H7.Comparison
