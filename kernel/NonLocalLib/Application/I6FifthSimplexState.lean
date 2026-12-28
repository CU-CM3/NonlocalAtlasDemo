module

public import NonLocalLib.Application.I6FifthTraceExact
public import NonLocalLib.Application.I6FifthBoxState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both state estimates with the simplicial trial space and a geometric cell count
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
    (E : Axes d) (he : E.region Ξ.board) (S : Scale s Y)
variable [NeZero d]


include hh hell hiD in
-- claim: I6-t5-3@1
/-- Rectangular domain with scalar diffusion and a simplicial grid.
The estimate includes exact identification of the bottom space (5.7)
and the quantitative logarithmic height for the full state. -/
theorem simplex_state (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) {o : Plane d} (cover : body Ξ.board ⊆ closedBall o (Q*κ/C))
    {x u : Lp ℝ 2 (baseVol Ξ.board)} {R₀ : ℝ} (hx : B.sob (1-s) x R₀)
    (hu : fractional B.basis B.e s x u) :
    let J := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M (E.hats he (Ξ.physical hd ha hc) D Ξ.shapes).trial
    V.map J.toLinearMap = Ξ.space ∧
    let K := linearSize (costFactor A) C d N * κ
    let R := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) x
    ‖state J x - discrete J V x‖ ≤ rateFactor s γ K B.c Q * R ∧
    ((1+s)/((d:ℝ)+1) * Real.log (cellNumber ι M) ≤ B.c * Y / 2 →
      ‖u - discrete J V x‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ K B.c Q) * R) := by
  have hnum := Ξ.enumeration hd layers diam hq cover
  refine ⟨Ξ.trace_exact _ S (D.injective ha) grade layers,?_⟩
  exact box_state (Ξ := Ξ.patches) (Ξ.physical hd ha hc) hh hell hiD E he Ξ.shapes S
    diam height grade layers hq hnum hx hu

#print axioms simplex_state

end NonLocalLib.Application.I6.Graded.Fifth
