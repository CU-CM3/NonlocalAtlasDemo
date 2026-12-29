module
public import NonLocalLib.Application.I6MappedHats
public import NonLocalLib.Application.I6PhysicalEstimate
public import NonLocalLib.Application.I6DomainCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · combining the strong-load test and the isoparametric inverse bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Hats
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}


open Coordinates Inverse Mesh
variable [CompleteSpace F] [Fintype σ] {D : Form T B A} (U : Hats D) {J κ : ℝ}

theorem base_estimates (P : Fifth.Physical T A ρ) (hh : h ≤ A)
    (hp : BoundaryPicks T) (hell : Elliptic D) (ht : D.completeTests)
    (hj : 0 < J) (G : IsoGrid T (h/J)) (diam : h = κ/(M:ℝ)) :
    B.Ritz U.trial (linearSize (costFactor A) C d N * κ / (M:ℝ)) ∧
    0 < coefficient d d A J A / κ ∧
    B.Inverse (U.trial.map B.inc.toLinearMap) (coefficient d d A J A / κ * M) := by
  have hκ : 0 < κ := by
    have h0 : 0 < κ/(M:ℝ) := diam ▸ T.positive
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg M))) h0
  refine ⟨?_,div_pos (coefficient_pos _ _ P.factor _ (T.positive.trans_le hh)) hκ,
    scale_inverse (G.inverse U P P.factor hj hh) diam⟩
  rw [mul_div_assoc,← diam]
  exact (U.coordinates P hh).ritz (U.horizontal P hh hp hell ((D.no_missing_modes hell).mp ht))

#print axioms base_estimates

end NonLocalLib.Application.I6.Graded.Fifth.Hats
