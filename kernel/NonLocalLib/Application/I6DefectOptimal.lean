module
public import NonLocalLib.Application.I6DefectMesh
public import NonLocalLib.Application.I6FifthOptimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The optimal estimate with the exceptional load term retained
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
    (hell : Elliptic D) (L : Hats D) {U : Submodule ℝ F} [FiniteDimensional ℝ U]
    (hs : L.trial ≤ U) (S : Scale s Y)
open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {J₀ μ R₀ a b : ℝ} {z w u : Lp ℝ 2 (baseVol T)}
    (O : Ordinary T τ G) (hl : collars T τ J₀)

include hh hp hell hs hl in
-- claim: I6-t5-10@1
/-- For (5.15) and (5.16) carry the same explicit mesh-dependent
quantity through the state and adjoint equations. It can be evaluated
on the original nodal space. No uniform bound on it is assumed. -/
theorem defect_optimal {lo hi : G} (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : ∀ᵐ x ∂baseVol T, O.val lo x ≤ O.val hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → O.trace lo ≤ 0 ∧ 0 ≤ O.trace hi)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ boxOf (baseVol T) (O.val lo) (O.val hi)) (hw : w ∈ boxOf (baseVol T) (O.val lo) (O.val hi))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S (D.injective P.factor)).J) u μ)
      (boxOf (baseVol T) (O.val lo) (O.val hi)) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S (D.injective P.factor)).J (gridSpace B S (D.injective P.factor) γ M U)) u μ)
      (boxOf (baseVol T) (O.val lo) (O.val hi)) w) :
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M U
    let r := rateFactor s γ (Hats.gridCost D U κ M) B.c Q *
      countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) z + B.size (1-s) u)
    let c := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ c * r ∧
      ‖discrete J V w - state J z‖ ≤ ((B.embed s)^2 * c + 1) * r := by
  have mesh := L.defect_mesh P hh hp hell hs S diam height grade layers
  let _ := O.lattice
  let X := O.data D hl P.factor
  let J := (cylinder B S (D.injective P.factor)).J
  let V := gridSpace B S (D.injective P.factor) γ M U
  have cl := boxOf_closed (baseVol T) (O.val lo) (O.val hi)
  have cv := boxOf_convex (baseVol T) (O.val lo) (O.val hi)
  have h₁ := (minimum_iff (state J) u μ cl cv hm hz).mp first
  have h₂ := (minimum_iff (discrete J V) u μ cl cv hm hw).mp second
  have hr := X.admissible_order (D := cylinder B S (D.injective P.factor))
    (lo := lo) (hi := hi) hab hm sign hu hz h₁
  exact mesh.variational (n:=d) (number_pos layers) (zero_le_one.trans hq)
    (number_le hq number) hm hz hw h₁ h₂ hr hu.exact_norm.1

#print axioms defect_optimal

end NonLocalLib.Application.I6.Graded.Fifth
