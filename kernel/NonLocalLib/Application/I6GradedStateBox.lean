module

public import NonLocalLib.Application.I6GradedRitzProof
public import NonLocalLib.Application.I6GradedMeanProof
public import NonLocalLib.Application.I6GradedTrace
public import NonLocalLib.Application.I6GradedSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from the reference cells to the tensor estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {T : Board d h C N ι σ}

namespace Coordinates
open Mesh NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
variable (P : Coordinates T B U W Z A ρ)
variable [CompleteSpace H] [CompleteSpace F] [CompleteSpace E]
    [U.HasOrthogonalProjection] {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {D : Slab B E s Y} {κ Q cells : ℝ}


omit [CompleteSpace E] [V.HasOrthogonalProjection] in
theorem grid (reg : P.Regular) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (tensor : D.TensorSpace γ M U V) :
    Mesh D U V γ M (linearSize A C d N * κ) := by
  refine ⟨height,grade,layers,?_,tensor⟩
  rw [mul_div_assoc,← diam]
  exact P.ritz reg

-- claim: I6-t5-3@1
/-- (5.8) and (5.9), with the two horizontal approximation constants derived
from the reference cell estimates. This uses regularity of the inverse
on the base. The second part records the lower bound on the height that
is used to absorb the exponential tail. -/
theorem state_comparison (reg : P.Regular) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (tensor : D.TensorSpace γ M U V)
    (hc : 0 < cells) (hq : 0 ≤ Q)
    (number : cells ≤ (Q*M)^(d+1)) {x u : H}
    {R₀ : ℝ} (hx : B.sob (1-s) x R₀)
    (hu : fractional B.basis B.e s x u) :
    let L := linearSize A C d N * κ
    let R := countRate Y (2*s) (1+s) cells d * B.size (1-s) x
    ‖state D.J x - discrete D.J V x‖ ≤ rateFactor s γ L B.c Q * R ∧
    ((1+s)/((d:ℝ)+1) * Real.log cells ≤ B.c * Y / 2 →
      ‖u - discrete D.J V x‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ L B.c Q) * R) := by
  simpa only [mul_assoc] using
    (P.grid reg diam height grade layers tensor).both_traces hc hq number hx.exact_norm.1 hu

#print axioms state_comparison

end Coordinates

end NonLocalLib.Application.I6.Graded
