module

public import NonLocalLib.Application.I6MatrixAngle
public import NonLocalLib.Kernel.AngleRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Rectangular bases with any symmetric Lipschitz principal part

Coercivity and the upper bound imply density in the physical L² space. The given estimate (3.3) now closes the strong domain for all weak data, without assuming a dense range or small anisotropy.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

namespace Axes
variable (E : Axes d) (hx : E.region T) (D : Form T B A) [CompleteSpace F]
include hx

theorem matrix_dense (hm : D.regularMatrix) (ha : 1 ≤ A) :
    Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) := by
  obtain ⟨M⟩ := D.entries hm
  apply D.remove_shift M.shift_pos
  apply AngleRange.dense _ (b := M.upperCost) (show 0 ≤ 4*A by linarith)
    (E.source_dense D hx M.shift_pos)
  rintro x ⟨f,p,hz,rfl⟩
  obtain ⟨v,hv,hb,hg⟩ := D.smooth_strong f hz
  obtain ⟨y,he,hy⟩ := M.recover p hx hg ha
  exact ⟨_,D.raised_mem y v hv he,M.angle p hx hb hg hy ha he,M.size p hx hb hg hy ha⟩

-- claim: I6-t5-3@1
/-- Strong graph membership for the weak solution on a box. The
reaction may be bounded measurable and nonnegative. -/
theorem matrix_regular (hm : D.regularMatrix) (ha : 1 ≤ A) (hell : Elliptic D)
    (x : Lp ℝ 2 (baseVol T)) : B.inc.adjoint x ∈ D.strong :=
  D.complete_range hell (E.matrix_dense hx D hm ha) x

theorem matrix_modes (hm : D.regularMatrix) (ha : 1 ≤ A) (hell : Elliptic D) :
    ∀ i, B.mode i ∈ D.strong :=
  D.mode_strong hell (E.matrix_dense hx D hm ha)

#print axioms matrix_regular
#print axioms matrix_modes

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
