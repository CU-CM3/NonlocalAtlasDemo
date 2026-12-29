module
public import NonLocalLib.Application.I6PerturbedDensity
public import NonLocalLib.Application.I6Regions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · A sufficient matrix criterion on sloping simplices

The size condition is explicit. The Lipschitz constant may be large. The reference simplex is the ordered chamber, not an arbitrary affine image.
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form

variable (D : Form T B A) [CompleteSpace F]

/-- A sufficient condition for the comparison proof. It is stronger
than the qualitative coefficient assumptions of the paper. -/
def controlledDeviation :=
  ∃ c δ, 0 < c ∧ 0 ≤ δ ∧ D.nearScalar c δ ∧ (d:ℝ)^2*δ*Real.sqrt A < 1

theorem comparison_tests (ha : 1 ≤ A) (hm : D.regularMatrix) (he : Elliptic D)
    (hc : D.controlledDeviation)
    (hd : Dense (D.shifted : Set (Lp ℝ 2 (baseVol T)))) : D.completeTests := by
  obtain ⟨M⟩ := D.entries hm
  obtain ⟨_,_,h₀,h₁,h₂,h₃⟩ := hc
  exact M.perturbed_density hm ha he h₂ h₁ h₀ h₃ hd

end Form

namespace Axes.Chamber
variable {E : Axes d} (S : E.Chamber T)
variable [NeZero d] [Nonempty ι] [CompleteSpace F] {D : Form T B A}
include S

theorem perturbed_tests (ha : 1 ≤ A) (hm : D.regularMatrix) (he : Elliptic D)
    (hc : D.controlledDeviation) : D.completeTests :=
  D.comparison_tests ha hm he hc (S.shifted D S.hub.strips.choose_spec ha)

-- claim: I6-t5-3@1
/-- The comparison argument supplies strong regularity on the ordered
simplex for a variable Lipschitz symmetric matrix under the displayed
small-deviation condition. Off-diagonal entries are allowed. -/
theorem perturbed_strong (ha : 1 ≤ A) (hm : D.regularMatrix) (he : Elliptic D)
    (hc : D.controlledDeviation) (x : Lp ℝ 2 (baseVol T)) :
    B.inc.adjoint x ∈ D.strong :=
  D.complete_range he (D.dual.mp (S.perturbed_tests ha hm he hc)) x

#print axioms Form.comparison_tests
#print axioms perturbed_tests
#print axioms perturbed_strong

end Axes.Chamber

end NonLocalLib.Application.I6.Graded.Fifth
