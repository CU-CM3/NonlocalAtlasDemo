module

public import NonLocalLib.Application.E7FifthFrontKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
/-!
# E7 · Fractional energy on pairs of points

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 4–6 and 11–12.
Use Lebesgue product measure on both copies of the physical space.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Dissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R ρ H₀ m ℓ θ F : ℝ} {f g W φ : E → ℝ}

abbrev pairs (E : Type*) [MeasureSpace E] : Measure (E × E) :=
  volume.prod volume

def diff (b : ℝ) (u : E → ℝ) (p : E × E) :=
  radial (b+2) (p.1-p.2) * (u p.1-u p.2)^2

def diss (b : ℝ) (u : E → ℝ) := ∫ p, diff b u p ∂pairs E

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [InnerProductSpace ℝ E] in
theorem diff_nn (b : ℝ) (u : E → ℝ) (p : E × E) : 0 ≤ diff b u p :=
  mul_nonneg (rad_nn _ _) (sq_nonneg _)

omit [Nontrivial E] in
theorem diss_nn (b : ℝ) (u : E → ℝ) : 0 ≤ diss b u :=
  integral_nonneg (diff_nn _ _)

end Dissipation

end NonLocalLib.Application.E7Fifth
