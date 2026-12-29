module
public import NonLocalLib.Kernel.PulseOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An even averaging kernel preserves affine functions exactly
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

variable {s t K M R L : ℝ} {f g : E → ℝ} {y z p : E}

variable (A : E →L[ℝ] ℝ)

theorem odd_pulse (hr : 0 < r) : (∫ y, A y * pulse E hr y) = 0 := by
  have eq : (fun y => A (-y) * pulse E hr (-y)) = fun y => -(A y * pulse E hr y) := by
    ext y
    rw [map_neg,neg_mul,show pulse E hr (-y) = pulse E hr y from (bubble E hr).normed_neg y]
  have h := integral_neg_eq_self (fun y => A y * pulse E hr y) volume
  rw [eq,integral_neg] at h
  linarith

theorem affine_mean (hr : 0 < r) (hf : Continuous f) (x : E) :
    smoothScreen (fun y => f y - A (y-x)) hr x = smoothScreen f hr x := by
  have hd := pulse_data E hr
  have hi : Integrable (fun y => A y * pulse E hr y) volume :=
    (A.continuous.mul hd.1.continuous).integrable_of_hasCompactSupport hd.2.1.mul_left
  have hp : Integrable (fun y => f (x-y) * pulse E hr y) volume :=
    ((hf.comp (continuous_const.sub continuous_id)).mul
      hd.1.continuous).integrable_of_hasCompactSupport hd.2.1.mul_left
  unfold smoothScreen
  rw [convolution_eq_swap,convolution_eq_swap]
  change (∫ y, (f (x-y) - A (x-y-x)) * pulse E hr y) = ∫ y, f (x-y) * pulse E hr y
  simp only [sub_right_comm x _ x,sub_self,zero_sub,map_neg,sub_neg_eq_add,add_mul]
  rw [integral_add hp hi,odd_pulse,add_zero]

#print axioms odd_pulse
#print axioms affine_mean

end NonLocalLib.Kernel.Slicing
