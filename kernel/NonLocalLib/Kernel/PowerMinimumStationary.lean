module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumVariation
public import NonLocalLib.Kernel.PowerMinimumControl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# First variation under linear perturbations of a minimizing state
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
variable {F : Y → E → ℝ}

variable {B : Y → E → E →L[ℝ] ℝ}


variable [Fact (1 ≤ ENNReal.ofReal p)]

theorem stationary (hF : Density μ p F) (hp : 0 < p)
    (hB : ∀ᵐ x ∂μ, ∀ z, HasFDerivAt (F x) (B x z) z)
    (G : Values μ p →L[ℝ] Vector μ p E) (L : Values μ p →L[ℝ] ℝ)
    (u v : Values μ p)
    (hmin : ∀ t : ℝ, energy F G L u ≤ energy F G L (u + t • v)) :
    Integrable (fun x => B x (G u x) (G v x)) μ ∧
    (∫ x, B x (G u x) (G v x) ∂μ) = L v := by
  have hlo (w : Values μ p)
      (hw : ∀ t : ℝ, energy F G L u ≤ energy F G L (u + t • w)) :
      L w ≤ ∫ x, B x (G u x) (G w x) ∂μ := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds (variation hF hp hB (G u) (G w)).2
      (fun i => ?_)
    have h := hw (step i)
    rw [energy,energy,map_add,map_smul,map_add,map_smul,smul_eq_mul] at h
    exact (le_inv_mul_iff₀ (step_pos i)).mpr (by linarith only [h])
  refine ⟨(variation hF hp hB (G u) (G v)).1,le_antisymm ?_ (hlo _ hmin)⟩
  have hn := hlo (-v) (fun t => by rw [smul_neg,← neg_smul]; exact hmin _)
  rw [map_neg,map_neg] at hn
  have he : (fun x => B x (G u x) ((-G v) x)) =ᵐ[μ] fun x => -(B x (G u x) (G v x)) := by
    filter_upwards [Lp.coeFn_neg (G v)] with x he
    simp only [he,Pi.neg_apply,map_neg]
  rw [integral_congr_ae he,integral_neg] at hn
  exact neg_le_neg_iff.mp hn

end NonLocalLib.Kernel.PowerMinimum
