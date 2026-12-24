module

public import NonLocalLib.Application.N3EnergyCutoff
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Smoothing of truncated rows and translated moments

For any L¹ density on a measurable part of the real line
the positive-distance kernel integral is a continuous
function of the center, even when the profile has jumps.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {q : ℝ → ℝ≥0} {r δ : ℝ} {D : Set ℝ} {g : ℝ → ℝ}

def averaged (q : ℝ → ℝ≥0) (r : ℝ) (D : Set ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  ∫ y in D, cutoff q r (y-x) * g y

theorem weighted_integrable (p : Radial q δ) (mono : AntitoneOn q (Ioi 0))
    (hr : 0 < r) (i : IntegrableOn g D) (x : ℝ) :
    IntegrableOn (fun y => cutoff q r (y-x) * g y) D := by
  have m : Measurable (fun y => cutoff q r (y-x)) :=
    (cutoff_meas p r).comp (measurable_id.sub_const _)
  refine (i.norm.const_mul (q r : ℝ)).mono'
    (m.aestronglyMeasurable.mul i.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul,Real.norm_eq_abs (cutoff _ _ _)]
  exact mul_le_mul_of_nonneg_right (cutoff_bound mono hr _) (norm_nonneg _)

theorem averaged_continuous (p : Radial q δ) (mono : AntitoneOn q (Ioi 0))
    (hr : 0 < r) (i : IntegrableOn g D) :
    Continuous (averaged q r D g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_dominated (F := fun t y => cutoff q r (y-t) * g y)
    (Eventually.of_forall fun t => (weighted_integrable p mono hr i t).aestronglyMeasurable)
    _ (i.norm.const_mul (q r : ℝ))
  · have h := (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae (cutoff_ae mono hr)
    filter_upwards [h.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
    exact ((show ContinuousAt (cutoff q r) (y-x) from hy).comp
      (show ContinuousAt (fun t : ℝ => y-t) x by fun_prop)).mul continuousAt_const
  · filter_upwards with t
    filter_upwards with y
    rw [norm_mul,Real.norm_eq_abs (cutoff _ _ _)]
    exact mul_le_mul_of_nonneg_right (cutoff_bound mono hr _) (norm_nonneg _)

#print axioms averaged_continuous

end NonLocalLib.Application.N3.Mixed
