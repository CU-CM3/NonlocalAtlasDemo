module

public import NonLocalLib.Application.H3FifthNoTail
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Compactness turns homogeneous scaling into a contracting linear step
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Orbit
variable {z : ℂ} {g d : ℝ → ℝ} {a b h L R p : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {T : V ≃L[ℝ] V} {B q : ℝ}

/-- Only the real log-modulus scaling is needed for the growth argument.
The maps at distinct scales need not be related to one another. -/
structure Scales (F : V → ℝ) : Prop where
  continuous : Continuous F
  positive : ∀ x ≠ 0, 0 < F x
  dilation : ∀ r > 0, ∃ T : V ≃L[ℝ] V, ∀ x, F (T x) = r * F x

structure Reduction (F : V → ℝ) (T : V ≃L[ℝ] V) (B q : ℝ) : Prop where
  large : 1 < B
  step : 1 < q
  contract : ∀ x, 2 * ‖T x‖ ≤ ‖x‖
  lower : ∀ x, ‖x‖ ≤ B * ‖T x‖
  law : ∀ x, F x = q * F (T x)

theorem contract_of_ball (T : V ≃L[ℝ] V)
    (h : ∀ y, ‖y‖ ≤ 1 → ‖T y‖ ≠ 1/2) (x : V) : 2 * ‖T x‖ ≤ ‖x‖ := by
  by_contra! hx
  have hp := (norm_nonneg x).trans_lt hx
  have ht : 0 < ‖T x‖ := by linarith
  let y := (2 * ‖T x‖)⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    rw [show y = (2 * ‖T x‖)⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp,mul_one]
    exact hx.le
  apply h y hy
  rw [show y = (2 * ‖T x‖)⁻¹ • x from rfl,map_smul,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr hp.le)]
  field_simp

theorem Scales.reduction [ProperSpace V] [Nontrivial V] (h : Scales F) :
    ∃ (T : V ≃L[ℝ] V) (B q : ℝ), Reduction F T B q := by
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0:V) (1/2)).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) h.continuous.continuousOn
  have hn : v ≠ 0 := by
    intro he
    simp [he] at hv
  have hp := h.positive v hn
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:V) 1).exists_bound_of_continuousOn
    h.continuous.continuousOn
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min one_pos
    (div_pos hp (show 0 < |C| + 1 by positivity)))
  obtain ⟨T,he⟩ := h.dilation u hu
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hu'
  let B := max 2 ‖T.symm.toContinuousLinearMap‖
  refine ⟨T,B,u⁻¹,⟨lt_of_lt_of_le one_lt_two (le_max_left _ _),
    (one_lt_inv₀ hu).mpr ha,contract_of_ball T ?_,?_,?_⟩⟩
  · intro y hy hty
    have hm : F v ≤ F (T y) := hmin (by simpa [Metric.mem_sphere] using hty)
    have hh := hC y (by simpa [Metric.mem_closedBall] using hy)
    have hf : F y ≤ |C|+1 :=
      (le_abs_self _).trans ((show |F y| ≤ C from hh).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right zero_le_one)))
    rw [he] at hm
    exact ((lt_div_iff₀ (show 0 < |C| + 1 by positivity)).mp hb).not_ge
      (hm.trans (mul_le_mul_of_nonneg_left hf hu.le))
  · intro x
    calc
      ‖x‖ = ‖T.symm.toContinuousLinearMap (T x)‖ := by
        change ‖x‖ = ‖T.symm (T x)‖
        rw [T.symm_apply_apply]
      _ ≤ _ := (T.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  intro x
  rw [he,inv_mul_cancel_left₀ hu.ne']

#print axioms Scales.reduction

end Orbit

end NonLocalLib.Application.H3Fifth
