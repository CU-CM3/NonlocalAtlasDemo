module

public import NonLocalLib.Application.I6FifthCalibration
public import NonLocalLib.Application.I6FifthSimplexState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A calibrated graded simplicial method with both state estimates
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
    (hell : Elliptic D) (hiD : D.scalarDiffusion)
    (E : Axes d) (he : E.region Ξ.board) (hs : s ∈ Ioo (0:ℝ) 1) {b : ℝ} (hb : 0 ≤ b)
variable [NeZero d]


include hh hell hiD in
-- claim: I6-t5-3@1
/-- The free margin b gives a logarithmic height family for (5.9).
The base is a box triangulated by simplices and the principal part
is Lipschitz scalar diffusion. -/
theorem calibrated_state (diam : h = κ/(M:ℝ))
    (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) {o : Plane d} (cover : body Ξ.board ⊆ closedBall o (Q*κ/C))
    {x u : Lp ℝ 2 (baseVol Ξ.board)} {R₀ : ℝ} (hx : B.sob (1-s) x R₀)
    (hu : fractional B.basis B.e s x u) :
    let Y := calibrated d B.c s b (cellNumber ι M)
    let S := chosen d B.pos hs hb (cellNumber ι M)
    let J := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M (E.hats he (Ξ.physical hd ha hc) D Ξ.shapes).trial
    V.map J.toLinearMap = Ξ.space ∧
    let K := linearSize (costFactor A) C d N * κ
    let R := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) x
    ‖state J x - discrete J V x‖ ≤ rateFactor s γ K B.c Q * R ∧
    ‖u - discrete J V x‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ K B.c Q) * R := by
  have h := simplex_state hd ha hc hh hell hiD E he (chosen d B.pos hs hb (cellNumber ι M))
    diam (at_least_one d B.pos hs hb) grade layers hq cover hx hu
  exact ⟨h.1,h.2.1,h.2.2 (sufficient d B.pos hs hb)⟩

#print axioms calibrated_state

end NonLocalLib.Application.I6.Graded.Fifth
