module

public import NonLocalLib.Application.I6GradedGridCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace errors on the constructed graded product grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {T : Board d h C N ι σ} {D : Slab B E s Y}

namespace Cylinder
open Mesh Coordinates NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
variable [CompleteSpace H] [CompleteSpace F] [FiniteDimensional ℝ U] [Nonempty ι]
    (P : Coordinates T B U W Z A ρ) (S : Scale s Y) (hinj : Function.Injective B.inc)
    {κ Q : ℝ}

-- claim: I6-t5-3@1
/-- The two comparisons for the actual product of the base trial space and
the graded continuous piecewise affine space, with the cardinality of the
product partition. The lower bound on the truncation height is explicit.
The horizontal regularity and coordinate hypotheses remain to be realized. -/
theorem state_grid (reg : P.Regular) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    {x u : H} {R₀ : ℝ} (hx : B.sob (1-s) x R₀)
    (hu : fractional B.basis B.e s x u) :
    let J := (cylinder B S hinj).J
    let V := gridSpace B S hinj γ M U
    let L := linearSize A C d N * κ
    let R := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) x
    ‖state J x - discrete J V x‖ ≤ rateFactor s γ L B.c Q * R ∧
    ((1+s)/((d:ℝ)+1) * Real.log (cellNumber ι M) ≤ B.c * Y / 2 →
      ‖u - discrete J V x‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ L B.c Q) * R) :=
  P.state_comparison reg diam height grade layers
    (tensor_grid B S hinj grade layers U) (number_pos layers) (zero_le_one.trans hq)
    (number_le hq number) hx hu

#print axioms state_grid

end Cylinder

end NonLocalLib.Application.I6.Graded
