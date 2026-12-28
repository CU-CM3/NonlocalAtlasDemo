module

public import NonLocalLib.Application.A7FifthProfiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# From the integrated transform estimate to the actual supremum

Control the inverse transforms uniformly at all points. The same
constant bounds the least upper bound without requiring the maximum
to be attained.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

variable {F : X → ℂ}

theorem diff_point (h : Law J) (a : ℝ) (hA : 0 < A) (hf : Integrable F)
    (ht : 0 ≤ t) (x : X) : ‖density (loss J) F t x - density (heat a A) F t x‖ ≤
      gapIntegral J a A F t := by
  have hu := profile_integrable h.continuous.measurable h.loss_nonneg hf ht
  have hv := profile_integrable (show Measurable (heat (X:=X) a A) by unfold heat; fun_prop)
    (fun _ => by unfold heat; positivity) hf ht
  rw [density,density,Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,
    Real.fourier_eq,Real.fourier_eq,← integral_sub
      ((Real.fourierIntegral_convergent_iff (-x)).mpr hu)
      ((Real.fourierIntegral_convergent_iff (-x)).mpr hv)]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← smul_sub,Circle.norm_smul,profile,profile,← sub_mul,norm_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl

def maximumError (J : X → ℝ) (a A : ℝ) (F : X → ℂ) (t : ℝ) :=
  ⨆ x, ‖density (loss J) F t x - density (heat a A) F t x‖

theorem diff_norm (h : Law J) (a : ℝ) (hA : 0 < A) (hf : Integrable F) (ht : 0 ≤ t) :
    0 ≤ maximumError J a A F t ∧ maximumError J a A F t ≤ gapIntegral J a A F t := by
  have hh := diff_point h a hA hf ht
  refine ⟨?_,ciSup_le hh⟩
  have hb : BddAbove (Set.range fun x => ‖density (loss J) F t x - density (heat a A) F t x‖) :=
    ⟨gapIntegral J a A F t,by rintro _ ⟨x,rfl⟩; exact hh x⟩
  exact (norm_nonneg _).trans (le_ciSup hb (0:X))

theorem scaled_error [Nontrivial X] (h : Law J) (ha : 0 < a) (hA : 0 < A)
    (g : Expansion J a A) {u : State X} (hu : Integrable (wave u)) :
    Tendsto (fun t => t ^ ((finrank ℝ X:ℝ)/a) * maximumError J a A (wave u) t)
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (decay h ha hA g hu (wave_bound u))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (diff_norm h _ hA hu ht.le).1
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact mul_le_mul_of_nonneg_left (diff_norm h _ hA hu ht.le).2 (Real.rpow_nonneg ht.le _)

#print axioms scaled_error

end NonLocalLib.Application.A7.Fifth
