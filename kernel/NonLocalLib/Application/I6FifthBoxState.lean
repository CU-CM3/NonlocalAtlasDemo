module

public import NonLocalLib.Application.I6FifthBoxHub
public import NonLocalLib.Application.I6FifthState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The graded state estimate on a box from physical cells and disk paths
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

include hh hell hiD in
-- claim: I6-t5-3@1
/-- Every boundary moment and Sobolev hat is constructed from the cell
and face geometry. For scalar Lipschitz diffusion the mode regularity
follows from (3.3). The full trace uses the displayed height condition. -/
theorem box_state (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    {x u : Lp ℝ 2 (baseVol Ξ.board)} {R₀ : ℝ} (hx : B.sob (1-s) x R₀)
    (hu : fractional B.basis B.e s x u) :
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M (E.hats he P D W).trial
    let K := linearSize (costFactor A) C d N * κ
    let R := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) x
    ‖state J x - discrete J V x‖ ≤ rateFactor s γ K B.c Q * R ∧
    ((1+s)/((d:ℝ)+1) * Real.log (cellNumber ι M) ≤ B.c * Y / 2 →
      ‖u - discrete J V x‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ K B.c Q) * R) := by
  have hmodes := E.scalar_modes he D hiD P.factor hell
  exact physical_state P hh Ξ.boundary_picks hell hmodes (E.hats he P D W) S
    diam height grade layers hq number hx hu

#print axioms box_state

end NonLocalLib.Application.I6.Graded.Fifth
