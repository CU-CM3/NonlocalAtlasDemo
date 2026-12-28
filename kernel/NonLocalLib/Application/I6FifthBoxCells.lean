module

public import NonLocalLib.Application.I6FifthBoxHub
public import NonLocalLib.Application.I6FifthGraphCells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise constant controls on the geometric box mesh
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {Ξ : GridPatches d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol Ξ.board)) F}
variable [Fintype σ] {D : Form Ξ.board B A}
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
open Mesh Coordinates Cylinder
variable [CompleteSpace F] [Nonempty ι] {s Y γ κ Q : ℝ} {M : ℕ}
    (P : Physical Ξ.board A ρ) (hh : h ≤ A)
    (hell : Elliptic D) (hiD : D.scalarDiffusion)
    (E : Axes d) (he : E.region Ξ.board) (W : Shapes Ξ.board) (S : Scale s Y)
variable [NeZero d]
open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {μ R₀ a b : ℝ} {z w u : Lp ℝ 2 (baseVol Ξ.board)}

include hh hell hiD in
-- claim: I6-t5-16@1
/-- Both errors of (5.28) and (5.29) with constant endpoints.
The control lattice, Sobolev traces and mode regularity are constructed
on rectangular bases for scalar Lipschitz diffusion. -/
theorem box_cells (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : a ≤ b)
    (hm : 0 < μ) (sign : s ≤ 1/2 → a ≤ 0 ∧ 0 ≤ b)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ box (baseVol Ξ.board) a b) (hw : w ∈ discreteBox Ξ.board a b)
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S (D.injective P.factor)).J) u μ)
      (box (baseVol Ξ.board) a b) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S (D.injective P.factor)).J (gridSpace B S (D.injective P.factor) γ M (E.hats he P D W).trial)) u μ)
      (discreteBox Ξ.board a b) w) :
    ∃ v : HOne Ξ.board, values Ξ.board v = z ∧ (s ≤ 1/2 → (E.hub he).ordinary.trace v = 0) ∧
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M (E.hats he P D W).trial
    let K := (E.hub he).ordinary.param B s
    let A₀ := totalFactor s γ (linearSize (costFactor A) C d N * κ) (meanSize (costFactor A) d * κ) μ B * (Q*K) *
      (countRate Y (2*s) 1 (cellNumber ι M) d * (‖v‖ + B.size (1-s) u))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧
      B.sob s (discrete J V w - state J z) ((B.embed s * D₀+1)*A₀) := by
  have hmodes := E.scalar_modes he D hiD P.factor hell
  exact physical_cells P hh Ξ.boundary_picks hell hmodes (E.hats he P D W) S
    (E.hub he).ordinary (E.hub he).strips.choose_spec.family
    diam height grade layers hq number hab hm sign hu hz hw first second

#print axioms box_cells

end NonLocalLib.Application.I6.Graded.Fifth
