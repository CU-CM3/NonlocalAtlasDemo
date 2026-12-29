module
public import NonLocalLib.Application.I6DomainCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Separating the constant in (3.3) from the ellipticity bounds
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

/-- A statement about the loads that already have a second-order solution. -/
def graphEstimate (K : ℝ) : Prop :=
  ∀ (x : Lp ℝ 2 (baseVol T)) (q : MatrixSpace T),
    (D.pair (B.inc.adjoint x),q) ∈ secondGraph T → ‖q‖^2 ≤ K * ‖x‖^2

theorem single_constant : Elliptic D ↔ D.graphEstimate A := by
  constructor
  · exact fun he x q hq => he _ q hq x (fun w => B.inc.adjoint_inner_left w x)
  intro he v q hq x hx
  have hv := ext_inner_right ℝ (fun w => (B.inc.adjoint_inner_left w x).trans (hx w).symm)
  apply he x q
  rwa [hv]

/-- Change only the bookkeeping constant, keeping the coefficients and
the energy space literally the same. -/
def widen (ha : 1 ≤ A) (K : ℝ) : Form T B (max A K) where
  grad := D.grad
  diffusion := D.diffusion
  reaction := D.reaction
  smooth := D.smooth
  measurable := D.measurable
  elliptic := by
    filter_upwards [D.elliptic] with x hx
    intro v
    have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hx v)) (zero_lt_one.trans_le ha)
    exact (hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  bounded := by
    filter_upwards [D.bounded] with x hx
    exact fun v => (hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  nonnegative := by
    filter_upwards [D.nonnegative] with x hx
    exact ⟨hx.1,hx.2.trans (le_max_left _ _)⟩
  energy := D.energy
  domain := D.domain

theorem closed_of_estimate (ha : 1 ≤ A) {K : ℝ} (he : D.graphEstimate K) :
    IsClosed (D.loads : Set (Lp ℝ 2 (baseVol T))) := by
  let E := D.widen ha K
  have hE : Elliptic E := by
    rw [E.single_constant]
    exact fun x q hq => (he x q hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact E.loads_closed hE

#print axioms single_constant
#print axioms closed_of_estimate

end Form

end NonLocalLib.Application.I6.Graded.Fifth
