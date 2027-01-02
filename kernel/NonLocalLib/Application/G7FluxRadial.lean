module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Kernel.PowerFluxDerivative
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · The full p-th moment for a single radial weight
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Flux

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.PowerFlux
open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7ConsistencyEvent NonLocalLib.Application.G7Radial

open Submodule
open scoped Pointwise RealInnerProductSpace

variable {d : ℕ} {Φ : ℝ → ℝ} {B p : ℝ}

theorem integrable {f : Vec d → ℝ} (R : Radial Φ B) (hf : Continuous f) :
    Integrable f (κ d Φ) := by
  let _ := finite R d
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Vec d) 2).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    ((support Φ d).mono fun z hz => hC z (ball_subset_closedBall hz))

def constant (Φ : ℝ → ℝ) (p : ℝ) (o : Fin d) :=
  ∫ z, |z o|^p ∂κ d Φ

theorem moment_formula (R : Radial Φ B) (p : ℝ) (o : Fin d) :
    constant Φ p o = ∫ z : Vec d, Φ ‖z‖ * |z o|^p := by
  rw [constant,integral_kernel R,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ ball (0:Vec d) 2
  · rw [Set.indicator_of_mem hz]
  rw [Set.indicator_of_notMem hz,R.cutoff _ (le_of_not_gt (by simpa [mem_ball] using hz)),zero_mul]

theorem basis (i : Fin d) (z : Vec d) : ⟪e i,z⟫ = z i := by
  simp [e,EuclideanSpace.inner_single_left]

theorem unit (i : Fin d) : ‖e i‖ = 1 := by
  simp [e,EuclideanSpace.single]

theorem rotated (R : Radial Φ B) (o : Fin d) (q : Vec d) (p : ℝ) :
    (∫ z, |⟪q,z⟫|^p ∂κ d Φ) = ‖q‖^p * constant Φ p o := by
  let w := ‖q‖ • e o
  have hw : ‖w‖ = ‖q‖ := by simp [w,norm_smul,unit]
  let O := (ℝ ∙ (w-q))ᗮ.reflection
  have he : O w = q := Submodule.reflection_sub hw
  rw [← invariant R O (fun z => |⟪q,z⟫|^p),constant,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← he,O.inner_map_map,he]
  rw [show ⟪w,z⟫ = ‖q‖ * z o by rw [show w = ‖q‖ • e o from rfl,real_inner_smul_left,basis],
    abs_mul,abs_of_nonneg (norm_nonneg _),Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]

end NonLocalLib.Application.G7.Flux
