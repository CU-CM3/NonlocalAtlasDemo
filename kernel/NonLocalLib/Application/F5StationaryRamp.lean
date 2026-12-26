module

public import NonLocalLib.Application.F5StationaryComplement
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a radial ramp and its uniform derivative bound
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def shellArg (x : X) (r d : ℝ) (y : X) := ((2*r+d)*d)⁻¹ * (‖y-x‖^2-r^2)

def outsideRamp (x : X) (r d : ℝ) := Real.smoothTransition ∘ shellArg x r d

theorem shell_arg_smooth (x : X) (r d : ℝ) : ContDiff ℝ 2 (shellArg x r d) :=
  contDiff_const.mul (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const)

theorem ramp_smooth₂ (x : X) (r d : ℝ) : ContDiff ℝ 2 (outsideRamp x r d) :=
  Real.smoothTransition.contDiff.comp (shell_arg_smooth _ _ _)

theorem ramp_range (x y : X) (r d : ℝ) : outsideRamp x r d y ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem ramp_weight (x : X) (r d : ℝ) : WeightFn (outsideRamp x r d) := by
  refine ⟨(ramp_smooth₂ _ _ _).of_le (by norm_num),1,zero_lt_one,?_⟩
  intro y
  rw [abs_of_nonneg (ramp_range x y r d).1]
  exact (ramp_range _ _ _ _).2

theorem ramp_inner (hr : 0 < r) (hd : 0 < d) (hy : y ∈ closedBall x r) :
    outsideRamp x r d y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa [dist_eq_norm] using hy) _)

theorem ramp_outer (hr : 0 < r) (hd : 0 < d) (hy : y ∉ closedBall x (r+d)) :
    outsideRamp x r d y = 1 := by
  have hh : r+d < ‖y-x‖ := by simpa [dist_eq_norm] using hy
  apply Real.smoothTransition.one_of_one_le
  unfold shellArg
  rw [le_inv_mul_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖y-x‖-(r+d))]

theorem shell_deriv (x y v : X) (r d : ℝ) :
    fderiv ℝ (shellArg x r d) y v = ((2*r+d)*d)⁻¹ * (2*⟪y-x,v⟫) := by
  have h : HasFDerivAt (fun z : X => z-x) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const _
  have h' := (h.norm_sq.sub_const (r^2)).fun_const_smul (((2*r+d)*d)⁻¹)
  change fderiv ℝ (fun z : X => ((2*r+d)*d)⁻¹ • (‖z-x‖^2-r^2)) y v = _
  rw [h'.fderiv]
  simp [two_mul,inner_sub_left]

theorem ramp_deriv (x y v : X) (r d : ℝ) :
    fderiv ℝ (outsideRamp x r d) y v =
    ((2*r+d)*d)⁻¹ * (2*⟪y-x,v⟫) * deriv Real.smoothTransition (shellArg x r d y) := by
  have hh : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have ht := (hh.differentiable one_ne_zero (shellArg x r d y)).hasDerivAt
  have hc := (shell_arg_smooth x r d).differentiable (by norm_num) y
  rw [outsideRamp,fderiv_comp y ht.differentiableAt hc,ht.hasFDerivAt.fderiv,
    ContinuousLinearMap.comp_apply,shell_deriv]
  rfl

def slopeBound (L : ℝ) := ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ L

theorem slope_bound : ∃ L > (0:ℝ), slopeBound L := by
  have hf := (show ContDiff ℝ 1 Real.smoothTransition from
    Real.smoothTransition.contDiff).continuous_deriv_one
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max L 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact (hL t ht).trans (le_max_left _ _)
  have he : deriv Real.smoothTransition t = 0 := by
    rcases lt_or_ge t 0 with ht'|ht'
    · apply IsLocalMin.deriv_eq_zero
      exact Eventually.of_forall fun z =>
        (Real.smoothTransition.zero_of_nonpos ht'.le).trans_le (Real.smoothTransition.nonneg _)
    have hl : 1 ≤ t := le_of_not_gt (fun h => ht ⟨ht',h.le⟩)
    apply IsLocalMax.deriv_eq_zero
    exact Eventually.of_forall fun z =>
      (Real.smoothTransition.le_one _).trans_eq (Real.smoothTransition.one_of_one_le hl).symm
  rw [he,abs_zero]
  exact zero_le_one.trans (le_max_right _ _)

theorem ramp_deriv_bound (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r)
    (hd : 0 < d) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (outsideRamp x r d) y v| ≤
      (closedBall x (r+d) \ closedBall x r).indicator (fun _ => 2*L/d) y := by
  by_cases hy : y ∈ closedBall x (r+d) \ closedBall x r
  · have hh : ‖y-x‖ ≤ r+d := by simpa [dist_eq_norm] using hy.1
    have hi := (abs_real_inner_le_norm (y-x) v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hh)
    rw [ramp_deriv,indicator_of_mem hy,abs_mul,abs_mul,
      abs_of_pos (by positivity : 0 < ((2*r+d)*d)⁻¹),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi zero_le_two)
        (show 0 ≤ ((2*r+d)*d)⁻¹ by positivity)) (hb _) (abs_nonneg _)
          (by positivity)).trans ?_
    field_simp
    linarith
  rw [indicator_of_notMem hy]
  have he : fderiv ℝ (outsideRamp x r d) y = 0 := by
    by_cases h : y ∈ closedBall x r
    · apply IsLocalMin.fderiv_eq_zero
      exact Eventually.of_forall fun z =>
        (ramp_inner hr hd h).trans_le (ramp_range x z r d).1
    have hh : y ∉ closedBall x (r+d) := fun h' => hy ⟨h',h⟩
    apply IsLocalMax.fderiv_eq_zero
    exact Eventually.of_forall fun z =>
      (ramp_range x z r d).2.trans_eq (ramp_outer hr hd hh).symm
  simp [he]

#print axioms ramp_deriv_bound

end NonLocalLib.Application.F5.ClassicalArea
