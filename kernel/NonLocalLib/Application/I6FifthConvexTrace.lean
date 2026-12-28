module

public import NonLocalLib.Application.I6FifthConvex
public import NonLocalLib.Application.I6FifthRealTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ordinary Sobolev space, trace and control lattice on a convex base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Hub
variable (P : Hub T)

variable [NeZero d]

def ordinary : Ordinary T P.surface (HOne T) := P.strips.choose_spec.ordinary

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

/-- All ordinary control-space, lattice, trace and fractional embedding
data are derived on a convex base with a chosen centre. -/
def data (D : Form T B A) (ha : 1 ≤ A) :
    letI := P.ordinary.lattice
    LatticeData B (HOne T) (Lp ℝ 2 P.surface) := P.strips.choose_spec.latticeData D ha

#print axioms ordinary
#print axioms data

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
