module
public import NonLocalLib.Kernel.TangentPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular integration against a bounded radial kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}

theorem tangent_estimate (hj : Measurable J) (hC : 0 ≤ C)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K)
    (he : 0 < ε) (hw : Integrable w) (G : Body d → Body d) (q x : Body d) :
    (∫ ξ, clipped (chord (transverse d) ε w (ξ,x) - along q G (ξ,x)) ∂bondMeasure d C J) ≤
      C*K*(volume.real (ball (0:Body d) 1) *
        (⨍ y in ball x ε, |w y-w x-⟪y-x,G x⟫| / ε)) := by
  let : IsFiniteMeasure (volume.restrict (ball (0:Body d) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let R (y : Body d) := |w y-w x-⟪y-x,G x⟫| / ε
  have hi : Integrable (fun ξ => R (x+ε • ξ)) (volume.restrict (ball 0 1)) := by
    have ha := ((hw.comp_add_left x).comp_smul he.ne').integrableOn
      (s := ball (0:Body d) 1)
    have hb : Continuous (fun ξ : Body d => ⟪(x+ε • ξ)-x,G x⟫) := by fun_prop
    exact ((ha.sub (integrable_const _)).sub
      ((hb.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall)).abs.div_const _
  rw [bondMeasure,integral_withDensity_eq_integral_toReal_smul (weight_meas C hj)
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← rescale_ball he R x,← integral_const_mul]
  refine integral_mono_of_nonneg
    (.of_forall fun ξ => mul_nonneg ENNReal.toReal_nonneg (clipped_nonneg _))
    (hi.const_mul (C*K)) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
  rw [mem_ball,dist_zero_right] at hξ
  exact tangent_point hC (hJ _ ⟨norm_nonneg _,hξ⟩) he w G q x

#print axioms tangent_estimate

end NonLocalLib.Kernel.BondPassage
