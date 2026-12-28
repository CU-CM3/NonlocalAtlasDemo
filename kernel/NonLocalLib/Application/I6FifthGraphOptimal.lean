module

public import NonLocalLib.Application.I6FifthOptimal
public import NonLocalLib.Application.I6FifthSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two semidiscrete error bounds with intrinsic trace signs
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
variable [Fintype σ] {D : Form T B A}
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
open Mesh Coordinates Cylinder
variable [CompleteSpace F] [Nonempty ι] {s Y γ κ Q : ℝ} {M : ℕ}
    (P : Physical T A ρ) (hh : h ≤ A) (hp : BoundaryPicks T)
    (hell : Elliptic D) (modes : ∀ i, B.mode i ∈ D.strong)
    (L : Hats D) (S : Scale s Y)

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable [NeZero d] {μ R₀ a b : ℝ} {z w u : Lp ℝ 2 (baseVol T)}
    (G : LipschitzBase T)

include hh hp hell modes G in
-- claim: I6-t5-10@1
/-- The full control-space input is reduced to H¹ endpoints and the
domain's Lipschitz graphs. For small s, (3.4) is imposed intrinsically
as a zero Dirichlet boundary condition on each violation. The mesh,
form and strong-domain inputs remain explicit. -/
theorem graph_optimal {lo hi : HOne T} (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : ∀ᵐ x ∂baseVol T, values T lo x ≤ values T hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → values T lo ⊔ 0 ∈ Set.range B.inc ∧
      values T hi ⊓ 0 ∈ Set.range B.inc)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ boxOf (baseVol T) (values T lo) (values T hi)) (hw : w ∈ boxOf (baseVol T) (values T lo) (values T hi))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S (D.injective P.factor)).J) u μ)
      (boxOf (baseVol T) (values T lo) (values T hi)) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S (D.injective P.factor)).J (gridSpace B S (D.injective P.factor) γ M L.trial)) u μ)
      (boxOf (baseVol T) (values T lo) (values T hi)) w) :
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M L.trial
    let r := rateFactor s γ (linearSize (costFactor A) C d N * κ) B.c Q *
      countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) z + B.size (1-s) u)
    let c := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ c * r ∧
      ‖discrete J V w - state J z‖ ≤ ((B.embed s)^2 * c + 1) * r := by
  exact physical_optimal P hh hp hell modes L S G.ordinary G.geometric.family
    (lo := lo) (hi := hi) diam height grade layers hq number hab hm
    (fun hs => (G.ordinary.sign_iff D G.geometric.family P.factor lo hi).mpr (sign hs))
    hu hz hw first second

#print axioms graph_optimal

end NonLocalLib.Application.I6.Graded.Fifth
