module

public import NonLocalLib.Application.I6FifthTraceExact
public import NonLocalLib.Application.I6Regions
public import NonLocalLib.Application.I6FifthState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · State estimates with physical simplices and several base geometries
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


include hd hc hh hell in
-- claim: I6-t5-3@1
/-- The two L² bounds (5.8) and (5.9), including the exact P1 trace
and an explicit sufficient logarithmic height for the original state.
Region.rectangle admits the full variable symmetric matrix, Region.ordered
a scalar coefficient, and Region.general requires the dual test. -/
theorem region_state (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) {o : Plane d} (cover : body Ξ.board ⊆ closedBall o (Q*κ/C))
    {x u : Lp ℝ 2 (baseVol Ξ.board)} {R₀ : ℝ} (hx : B.sob (1-s) x R₀)
    (hu : fractional B.basis B.e s x u) :
    let J := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M (R.hats ha Ξ.shapes).trial
    V.map J.toLinearMap = Ξ.space ∧
    let K := linearSize (costFactor A) C d N * κ
    let R := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) x
    ‖state J x - discrete J V x‖ ≤ rateFactor s γ K B.c Q * R ∧
    ((1+s)/((d:ℝ)+1) * Real.log (cellNumber ι M) ≤ B.c * Y / 2 →
      ‖u - discrete J V x‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ K B.c Q) * R) := by
  have hnum := Ξ.enumeration hd layers diam hq cover
  refine ⟨Ξ.trace_exact _ S (D.injective ha) grade layers,?_⟩
  exact physical_state (Ξ.physical hd ha hc) hh Ξ.patches.boundary_picks hell (R.modes ha hell)
    (R.hats ha Ξ.shapes) S
    diam height grade layers hq hnum hx hu

#print axioms region_state

end NonLocalLib.Application.I6.Graded.Fifth
