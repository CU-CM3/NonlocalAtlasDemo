module

public import NonLocalLib.Application.I6FifthBoxHub
public import NonLocalLib.Application.I6FifthGraphOptimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-box controls on a rectangular mesh with scalar diffusion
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
-- claim: I6-t5-10@1
/-- The two L² errors of (5.15) and (5.16) for scalar
Lipschitz diffusion on a rectangular base. Only local data are required
for the nodal functions and the face routes. -/
theorem box_optimal {lo hi : HOne Ξ.board} (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : ∀ᵐ x ∂baseVol Ξ.board, values Ξ.board lo x ≤ values Ξ.board hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → values Ξ.board lo ⊔ 0 ∈ Set.range B.inc ∧
      values Ξ.board hi ⊓ 0 ∈ Set.range B.inc)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ boxOf (baseVol Ξ.board) (values Ξ.board lo) (values Ξ.board hi)) (hw : w ∈ boxOf (baseVol Ξ.board) (values Ξ.board lo) (values Ξ.board hi))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S (D.injective P.factor)).J) u μ)
      (boxOf (baseVol Ξ.board) (values Ξ.board lo) (values Ξ.board hi)) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S (D.injective P.factor)).J (gridSpace B S (D.injective P.factor) γ M (E.hats he P D W).trial)) u μ)
      (boxOf (baseVol Ξ.board) (values Ξ.board lo) (values Ξ.board hi)) w) :
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M (E.hats he P D W).trial
    let r := rateFactor s γ (linearSize (costFactor A) C d N * κ) B.c Q *
      countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) z + B.size (1-s) u)
    let c := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ c * r ∧
      ‖discrete J V w - state J z‖ ≤ ((B.embed s)^2 * c + 1) * r := by
  have hmodes := E.scalar_modes he D hiD P.factor hell
  exact physical_optimal P hh Ξ.boundary_picks hell hmodes (E.hats he P D W) S
    (E.hub he).ordinary (E.hub he).strips.choose_spec.family
    (lo := lo) (hi := hi) diam height grade layers hq number hab hm
    (fun hs => ((E.hub he).ordinary.sign_iff D (E.hub he).strips.choose_spec.family
      P.factor lo hi).mpr (sign hs)) hu hz hw first second

#print axioms box_optimal

end NonLocalLib.Application.I6.Graded.Fifth
