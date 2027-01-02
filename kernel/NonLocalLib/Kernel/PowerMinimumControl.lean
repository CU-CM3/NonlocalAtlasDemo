module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumDominates
public import NonLocalLib.Kernel.PowerMinimumDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coercivity for linearly perturbed potentials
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

variable [Fact (1 ≤ ENNReal.ofReal p)]


def energy (F : Y → E → ℝ) (G : Values μ p →L[ℝ] Vector μ p E)
    (L : Values μ p →L[ℝ] ℝ) (u : Values μ p) := value F (G u) - L u

theorem control (hp : 1 < p) (hF : Density μ p F)
    (G : Values μ p →L[ℝ] Vector μ p E) (L : Values μ p →L[ℝ] ℝ)
    {A : Set (Values μ p)} {M D : ℝ} (hM : 0 ≤ M)
    (hg : ∀ u ∈ A, ‖u‖ ≤ M * ‖G u‖ + D) :
    ∃ R : ℝ, ∀ u ∈ A, ‖u‖ ≤ energy F G L u + R := by
  obtain ⟨a,d,ha,he⟩ := lower hF (zero_lt_one.trans hp)
  obtain ⟨K,hK⟩ := dominates hp ha (show 0 ≤ (‖L‖+1)*M by positivity)
  refine ⟨K+(‖L‖+1)*D-d,fun u hu => ?_⟩
  have h₁ := (Real.le_norm_self (L u)).trans (L.le_opNorm _)
  have h₂ := mul_le_mul_of_nonneg_left (hg u hu) (show 0 ≤ ‖L‖+1 by positivity)
  unfold energy
  linarith only [he (G u),hK _ (norm_nonneg (G u)),h₁,h₂]

end NonLocalLib.Kernel.PowerMinimum
