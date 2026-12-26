module

public import NonLocalLib.Application.E6ChangeEquation
public import NonLocalLib.Application.E6LayerBoundary
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The constants for the dynamic boundary condition
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Clock

open E6TimePairing Spectral Module
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] {a b c : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {U V : ℝ≥0 → State E} {f g : State E}
    {φ : ℝ × E → ℝ}

def mu (σ : ℝ) := (2:ℝ)^(σ-1) * Real.Gamma (σ/2)/Real.Gamma (1-σ/2)

theorem mu_pos (hσ : σ ∈ Ioo (0:ℝ) 2) : 0 < mu σ :=
  div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (half_pos hσ.1)))
    (Real.Gamma_pos_of_pos (by linarith [hσ.2]))

def scale (hσ : σ ∈ Ioo (0:ℝ) 2) := mu σ * Column.cost hσ

theorem scale_pos (hσ : σ ∈ Ioo (0:ℝ) 2) : 0 < scale hσ :=
  mul_pos (mu_pos hσ) (Column.cost_pos hσ)

theorem same_trace {u : E → ℝ} {V W : Sobolev E hσ}
    (h : Represents u V) (h' : Represents u W) : V = W := by
  have he := unique_jump h.lift h'.lift
  exact (bridge E hσ).symm.injective (Subtype.ext he)

#print axioms scale_pos
#print axioms same_trace

end Clock

end NonLocalLib.Application.E6Continue
