module
public import NonLocalLib.Kernel.PhaseGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The line estimate disintegrated along an arbitrary unit direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} {k : ℕ} {U : Set E}
    {u v : E → ℝ} {G F : E → E} {h ε η : ℝ}

theorem WeakField.screen_gap (H : WeakField u G) (V : WeakField v F)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) (hh : 0 < h) (hs : h ≤ ε)
    (hv : ∀ᵐ x ∂volume, v x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z : Screen e ∂volume,
      (∫ t, gap u e h (point e z t)) ≤
      8 * (∫ t, v (point e z t) ^ 2) + 8 * ε ^ 2 * (∫ t, ‖F (point e z t)‖ ^ 2) +
        4 * ε * (∫ t, elastic v G (point e z t)) := by
  have hm : Measurable (elastic v G) :=
    ((measurable_const.sub V.meas).pow_const 2).mul (H.grad.norm.pow_const 2)
  have hg : Integrable (fun x => ⟪G x,e⟫ ^ 2) :=
    H.energy.mono_nonneg (((Integrable.inner_const H.density e).aemeasurable).pow_const 2).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun x => projection_square he _)
  filter_upwards [H.sections hd he,V.sections hd he,
    (split_integrable he hg).prod_left_ae,(split_integrable he V.energy).prod_left_ae,
    (split_integrable he (H.elastic_int V hv)).prod_left_ae,
    (split_integrable he V.square).prod_left_ae,(split_integrable he (H.gap_int e hh)).prod_left_ae]
      with z hu' hv' hg' hf' hG' hs' hi'
  have heq (t) : gap u e h (point e z t) =
      min (((u ∘ point e z) (t+h)-(u ∘ point e z) t)^2/h) 1 := by
    simp [gap,NonLocalLib.Kernel.Slicing.point,add_smul,add_assoc]
  have hp := (isometry_point he z).continuous.measurable
  simp_rw [heq] at hi' ⊢
  exact truncated_line hu' hv' hh hg' hf' (fun t => projection_square he _) hG'
    (fun t => mul_le_mul_of_nonneg_left (projection_square he _) (sq_nonneg _))
    ((V.grad.norm.pow_const 2).comp hp) (hm.comp hp) hs' hs hi'

#print axioms WeakField.screen_gap

end NonLocalLib.Kernel.PhaseField
