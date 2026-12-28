module

public import NonLocalLib.Application.I6FifthEnumeration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The horizontal subspace in the form domain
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
open scoped Classical
namespace SimplexGrid
variable (R : SimplexGrid d h C N ι σ)
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol R.board)) F} [Fintype σ]
    {D : Form R.board B A} (L : Hats D)


def trial (B : Base (Lp ℝ 2 (baseVol R.board)) F) := R.space.comap B.inc.toLinearMap

theorem trial_eq (ha : 1 ≤ A) : R.trial B = L.trial := by
  ext u
  change B.inc u ∈ R.space ↔ u ∈ L.trial
  rw [← R.trial_exact L]
  constructor
  · rintro ⟨w,hw,he⟩
    exact D.injective ha he ▸ hw
  exact fun h => ⟨u,h,rfl⟩

#print axioms trial_eq

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth
