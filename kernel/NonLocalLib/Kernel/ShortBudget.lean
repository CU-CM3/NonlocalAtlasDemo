module
public import NonLocalLib.Kernel.AbsoluteProbes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short-time bound from a one-sided differential inequality
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T h C R B M N : ℝ} {x v f df : ℝ → H} {P F G : ℝ → ℝ}

/-- No continuity of P is needed. At the minimum of F on a short initial
interval the energy inequality controls all intervening values of P. -/
theorem short_budget {D : ℝ} (hh : h ∈ Icc 0 T) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hshort : h*M ≤ 1/2)
    (hF : AbsolutelyContinuousOnInterval F 0 T)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (hb : ∀ t ∈ Icc 0 T, P t + F t ≤ F 0 + D)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), -(M * P t) - R ≤ deriv F t) :
    ∀ t ∈ Icc 0 h, P t ≤ 2*(D+T*R) ∧ F 0 - 2*(D+T*R) ≤ F t := by
  have hT := hh.1.trans hh.2
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hD : 0 ≤ D := by linarith [hn 0 h0,hb 0 h0]
  have hc : ContinuousOn F (Icc 0 T) := by simpa only [uIcc_of_le hT] using hF.continuousOn
  have sub : Icc 0 h ⊆ Icc 0 T := Icc_subset_Icc_right hh.2
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hh.1) (hc.mono sub)
  let Y := F 0 + D - F s
  have hY (t) (ht : t ∈ Icc 0 h) : P t ≤ Y :=
    le_sub_iff_add_le.mpr ((add_le_add le_rfl (hmin ht)).trans (hb t (sub ht)))
  have hpos := (hn s (sub hs)).trans (hY s hs)
  have hlow : s * (-(M*Y)-R) ≤ F s - F 0 := by
    apply ac_growth hF (sub hs)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right (sub hs).2) hd,
      ae_restrict_mem measurableSet_Icc] with t ht hst
    exact le_trans (sub_le_sub (neg_le_neg (mul_le_mul_of_nonneg_left
      (hY t (Icc_subset_Icc_right hs.2 hst)) hM)) le_rfl) ht
  have hm := (mul_le_mul_of_nonneg_right hs.2 hM).trans hshort
  have hu : Y ≤ 2*(D+T*R) := by
    have he : Y = F 0 + D - F s := rfl
    linarith [mul_le_mul_of_nonneg_right hm hpos,mul_le_mul_of_nonneg_right (sub hs).2 hR]
  intro t ht
  refine ⟨(hY t ht).trans hu,?_⟩
  have h' : F s ≤ F t := hmin ht
  unfold Y at hu
  linarith

#print axioms short_budget

end NonLocalLib.Kernel.Trajectory
