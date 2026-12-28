module

public import NonLocalLib.Application.I6FifthLift
public import NonLocalLib.Application.I6FifthUnique
public import NonLocalLib.Application.I6FifthLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A concrete H¹ realization and trace lattice from geometric strip data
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
variable {τ : Measure (Plane d)} {L δ : ℝ}
variable [IsFiniteMeasure τ]
namespace Strips
variable (S : Strips T τ L)

def includeFirst (f : First d) := (S.lift_first f).choose

theorem include_lift (f : Field d) : S.includeFirst (First.lift f) = joined T f := by
  apply value_injective
  exact (S.lift_first (First.lift f)).choose_spec.1

/-- Construction of the ordinary Sobolev space and trace. Neither the
trace operator nor the approximation of C¹ fields is part of the input. -/
def ordinary : Ordinary T τ (HOne T) where
  val := values T
  grad := gradients T
  trace := S.trace
  boundary := S.boundary
  injective := value_injective T
  norm_sq := ordinary_norm
  smooth := S.includeFirst
  value_smooth f := (S.lift_first f).choose_spec.1
  grad_smooth f := (S.lift_first f).choose_spec.2.1
  trace_smooth f := by
    change ∀ᵐ x ∂τ, S.trace (S.lift_first f).choose x = f.u x
    rw [(S.lift_first f).choose_spec.2.2]
    exact S.read_eq f.cont
  dense₂ := by
    simp_rw [S.include_lift]
    exact joined_dense T

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

def latticeData (D : Form T B A) (ha : 1 ≤ A) :
    letI := S.ordinary.lattice
    LatticeData B (HOne T) (Lp ℝ 2 τ) := S.ordinary.data D S.family ha

#print axioms ordinary
#print axioms latticeData

end Strips

end NonLocalLib.Application.I6.Graded.Fifth
