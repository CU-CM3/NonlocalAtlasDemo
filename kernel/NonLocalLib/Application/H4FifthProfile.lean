module

public import NonLocalLib.Application.H4FifthLaplaceLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Local and transformed integrability of a stable time derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}
variable {β t a : ℝ}

def profile (β : ℝ) (v : ℝ → E) (t : ℝ) := (β*t^(β-1)) • v (t^β)

omit [CompleteSpace E] in
theorem profile_cont (hv : Continuous v) (ht : 0 < t) :
    ContinuousAt (profile β v) t := by
  unfold profile
  exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht.ne'))).smul
    (hv.continuousAt.comp (continuousAt_id.rpow_const (Or.inl ht.ne')))

theorem power_integral (hβ : 0 < β) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t^(β-1) * Real.exp (-(a*t))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hβ ha]
  exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hβ)).ne'

omit [CompleteSpace E] in
theorem profile_good (hv : Curve v) (hβ : 0 < β) : Good (profile β v) := by
  intro a ha
  obtain ⟨M,_,hb⟩ := hv.bounded
  have hc : ContinuousOn (weighted a (profile β v)) (Ioi (0:ℝ)) :=
    fun t ht => ((continuousAt_const.mul continuousAt_id).rexp.smul
      (profile_cont hv.cont ht)).continuousWithinAt
  apply ((power_integral hβ ha).mul_const (β*M)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h₀ : 0 < t := ht
  change ‖weighted a (profile β v) t‖ ≤ t^(β-1) * Real.exp (-(a*t)) * (β*M)
  rw [weighted,profile,norm_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity),neg_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _) (by positivity))
    (Real.exp_pos _).le).trans_eq (by ring)

#print axioms profile_good

end NonLocalLib.Application.H4.Fifth
