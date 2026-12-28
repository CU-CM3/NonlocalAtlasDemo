module

public import NonLocalLib.Application.I6FifthTraceExact
public import NonLocalLib.Application.I6Regions
public import NonLocalLib.Application.I6FifthOptimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Optimal estimates with physical simplices and several base geometries
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {Ξ : SimplexGrid d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol Ξ.board)) F}
variable [Fintype σ] {D : Form Ξ.board B A}
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
open Mesh Coordinates Cylinder
variable [CompleteSpace F] [Nonempty ι] {s Y γ κ Q : ℝ} {M : ℕ}
    (hd : Ξ.distinct) (ha : 1 ≤ A) (hc : (2*C)^d ≤ A) (hh : h ≤ A)
    (hell : Elliptic D) (R : Region D) (S : Scale s Y)
variable [NeZero d]
open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {μ R₀ a b : ℝ} {z w u : Lp ℝ 2 (baseVol Ξ.board)}


include hd hc hh hell in
-- claim: I6-t5-10@1
/-- Variational control and state in L², (5.15) and (5.16). The two
geometric families prove the needed strong modes internally. For the
general Lipschitz case the dual condition is required explicitly. -/
theorem region_optimal {lo hi : HOne Ξ.board} (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) {o : Plane d} (cover : body Ξ.board ⊆ closedBall o (Q*κ/C))
    (hab : ∀ᵐ x ∂baseVol Ξ.board, values Ξ.board lo x ≤ values Ξ.board hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → values Ξ.board lo ⊔ 0 ∈ Set.range B.inc ∧
      values Ξ.board hi ⊓ 0 ∈ Set.range B.inc)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ boxOf (baseVol Ξ.board) (values Ξ.board lo) (values Ξ.board hi)) (hw : w ∈ boxOf (baseVol Ξ.board) (values Ξ.board lo) (values Ξ.board hi))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S (D.injective ha)).J) u μ)
      (boxOf (baseVol Ξ.board) (values Ξ.board lo) (values Ξ.board hi)) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S (D.injective ha)).J (gridSpace B S (D.injective ha) γ M (R.hats ha Ξ.shapes).trial)) u μ)
      (boxOf (baseVol Ξ.board) (values Ξ.board lo) (values Ξ.board hi)) w) :
    let J := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M (R.hats ha Ξ.shapes).trial
    let r := rateFactor s γ (linearSize (costFactor A) C d N * κ) B.c Q *
      countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) z + B.size (1-s) u)
    let c := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ c * r ∧
      ‖discrete J V w - state J z‖ ≤ ((B.embed s)^2 * c + 1) * r := by
  have hnum := Ξ.enumeration hd layers diam hq cover
  exact physical_optimal (Ξ.physical hd ha hc) hh Ξ.patches.boundary_picks hell (R.modes ha hell)
    (R.hats ha Ξ.shapes) S (R.ordinary ha) (R.boundary ha).family
    (lo := lo) (hi := hi) diam height grade layers hq hnum hab hm
    (fun hs => ((R.ordinary ha).sign_iff D (R.boundary ha).family ha lo hi).mpr (sign hs))
    hu hz hw first second

#print axioms region_optimal

end NonLocalLib.Application.I6.Graded.Fifth
