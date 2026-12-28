module

public import NonLocalLib.Application.I6FifthTraceExact
public import NonLocalLib.Application.I6Regions
public import NonLocalLib.Application.I6FifthCells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Cells estimates with physical simplices and several base geometries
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
-- claim: I6-t5-16@1
/-- Constant-cell control in L² and state trace in the spectral
order-s norm, (5.28) and (5.29). The box and ordered simplex cases
construct the regularity step. Other Lipschitz bases retain a dual test. -/
theorem region_cells (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) {o : Plane d} (cover : body Ξ.board ⊆ closedBall o (Q*κ/C))
    (hab : a ≤ b)
    (hm : 0 < μ) (sign : s ≤ 1/2 → a ≤ 0 ∧ 0 ≤ b)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ box (baseVol Ξ.board) a b) (hw : w ∈ discreteBox Ξ.board a b)
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S (D.injective ha)).J) u μ)
      (box (baseVol Ξ.board) a b) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S (D.injective ha)).J (gridSpace B S (D.injective ha) γ M (R.hats ha Ξ.shapes).trial)) u μ)
      (discreteBox Ξ.board a b) w) :
    ∃ v : HOne Ξ.board, values Ξ.board v = z ∧ (s ≤ 1/2 → (R.ordinary ha).trace v = 0) ∧
    let J := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M (R.hats ha Ξ.shapes).trial
    let K := (R.ordinary ha).param B s
    let A₀ := totalFactor s γ (linearSize (costFactor A) C d N * κ) (meanSize (costFactor A) d * κ) μ B * (Q*K) *
      (countRate Y (2*s) 1 (cellNumber ι M) d * (‖v‖ + B.size (1-s) u))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧
      B.sob s (discrete J V w - state J z) ((B.embed s * D₀+1)*A₀) := by
  have hnum := Ξ.enumeration hd layers diam hq cover
  exact physical_cells (Ξ.physical hd ha hc) hh Ξ.patches.boundary_picks hell (R.modes ha hell)
    (R.hats ha Ξ.shapes) S (R.ordinary ha) (R.boundary ha).family
    diam height grade layers hq hnum hab hm sign hu hz hw first second

#print axioms region_cells

end NonLocalLib.Application.I6.Graded.Fifth
