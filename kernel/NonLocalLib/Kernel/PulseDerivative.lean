module
public import NonLocalLib.Kernel.ScreenBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative of a screen average against translated compact tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

def translated (x : E) (hr : 0 < r) (y : E) := pulse E hr (x-y)

theorem translated_test (hr : 0 < r) (x : E) :
    ContDiff ℝ 1 (translated x hr) ∧ tsupport (translated x hr) ⊆ closedBall x r := by
  have h := pulse_data E hr
  refine ⟨h.1.comp (contDiff_const.sub contDiff_id),closure_minimal ?_ isClosed_closedBall⟩
  intro z hz
  have ha := subset_tsupport (pulse E hr) (show x-z ∈ Function.support _ from hz)
  rw [h.2.2.2.2,mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm] at ha
  exact ha

theorem translated_deriv (hr : 0 < r) (x z p : E) :
    fderiv ℝ (translated x hr) z p = fderiv ℝ (pulse E hr) (x-z) (-p) := by
  have h := ((pulse_data E hr).1.differentiable (by simp) (x-z)).hasFDerivAt
  have h' := (hasFDerivAt_id (𝕜:=ℝ) z).const_sub x
  exact DFunLike.congr_fun (h.comp z h').fderiv p

theorem smooth_has_deriv (hi : Integrable f volume) (hr : 0 < r) (x : E) :
    DifferentiableAt ℝ (smoothScreen f hr) x ∧
    ∀ p, fderiv ℝ (smoothScreen f hr) x p =
        ∫ z, f z * fderiv ℝ (translated x hr) z (-p) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  obtain ⟨hc,hk,_⟩ := pulse_data E hr
  have h := hk.hasFDerivAt_convolution_right L hi.locallyIntegrable hc x
  refine ⟨h.differentiableAt,fun p => ?_⟩
  unfold smoothScreen
  rw [h.fderiv,convolution_precompR_apply L hi.locallyIntegrable (hk.fderiv ℝ)
    (hc.continuous_fderiv one_ne_zero)]
  simp only [translated_deriv,neg_neg]
  rfl

#print axioms translated_test
#print axioms translated_deriv
#print axioms smooth_has_deriv

end NonLocalLib.Kernel.Slicing
