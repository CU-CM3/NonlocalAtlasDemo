module
public import NonLocalLib.Kernel.ObservedScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale-independent error for integrable kernels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}

theorem ae_moved {P : E → Prop} (hp : ∀ᵐ y, P y) (x : E) (hr : 0 < r) :
    ∀ᵐ ξ, P (x + r • ξ) := by
  have hx : ∀ᵐ ξ, P (x + ξ) := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae hp
  refine ae_of_ae_map (μ := volume) (p := fun ξ => P (x+ξ)) (f := fun ξ : E => r • ξ) (by fun_prop) ?_
  rw [Measure.map_addHaar_smul _ hr.ne']
  exact Measure.ae_smul_measure hx _

theorem observed_error (hw : Measurable w) (hb : ∀ᵐ y, ‖w y‖ ≤ M)
    {H : E → F} (hg : Integrable G) (hh : Integrable H)
    (x : E) (hr : 0 < r) :
    dist (observed x r G w) (observed x r H w) ≤ M * ∫ ξ, ‖G ξ - H ξ‖ := by
  have hm : Measurable (fun ξ => w (x + r • ξ)) := hw.comp (by fun_prop)
  have hi (A : E → F) (ha : Integrable A) :
      Integrable (fun ξ => ⟪w (x + r • ξ), A ξ⟫) := by
    refine (ha.norm.const_mul M).mono' (hm.aestronglyMeasurable.inner
      ha.aestronglyMeasurable) ?_
    filter_upwards [ae_moved hb x hr] with ξ he
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  unfold observed
  rw [Real.dist_eq,← integral_sub (hi G hg) (hi H hh),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      ((hg.sub hh).norm.const_mul M) ?_)
  filter_upwards [ae_moved hb x hr] with ξ he
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

#print axioms ae_moved
#print axioms observed_error

end NonLocalLib.Kernel.Observation
