module

public import NonLocalLib.Application.I6FifthBox
public import NonLocalLib.Application.I6FifthScalarDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong-domain regularity for variable scalar diffusion on rectangular bases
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

variable [NeZero d] [CompleteSpace F]
namespace Form
variable (D : Form T B A)

-- claim: I6-t5-3@1
/-- The only density input concerns the ordinary Dirichlet Laplacian
plus a positive constant. The Lipschitz variable diffusion may have
arbitrarily large contrast, and the reaction need not be continuous. -/
theorem scalar_dense (hi : D.scalarDiffusion) (ha : 1 ≤ A)
    (hd : Dense (D.shifted : Set (Lp ℝ 2 (baseVol T)))) :
    Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) := by
  obtain ⟨G⟩ := D.gap_exists hi ha
  exact G.dense ha hd

#print axioms scalar_dense

end Form

namespace Axes
variable (E : Axes d) (hx : E.region T) (D : Form T B A)

include hx in
-- claim: I6-t5-3@1
/-- Assumption (3.3) and the scalar diffusion hypothesis now suffice
for strong-domain membership of the weak solution for every L² datum
on a rectangular base. No right-hand side density is assumed. -/
theorem scalar_regular (hi : D.scalarDiffusion) (ha : 1 ≤ A) (he : Elliptic D)
    (x : Lp ℝ 2 (baseVol T)) : B.inc.adjoint x ∈ D.strong :=
  D.complete_range he (D.scalar_dense hi ha (E.shifted_full hx D ha)) x

include hx in
theorem scalar_modes (hi : D.scalarDiffusion) (ha : 1 ≤ A) (he : Elliptic D) :
    ∀ i, B.mode i ∈ D.strong :=
  D.mode_strong he (D.scalar_dense hi ha (E.shifted_full hx D ha))

#print axioms scalar_regular
#print axioms scalar_modes

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
