module

public import NonLocalLib.Application.I6FifthState
public import NonLocalLib.Application.I6FifthLower
public import NonLocalLib.Application.I6GradedTensorOptimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The semidiscrete optimal-control estimate on the physical mesh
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
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {J₀ μ R₀ a b : ℝ} {z w u : Lp ℝ 2 (baseVol T)}
    (O : Ordinary T τ G) (hl : collars T τ J₀)

include hh hp hell modes hl in
-- claim: I6-t5-10@1
/-- Both L² errors of Theorem 5.10. The variable box endpoints are in
ordinary H¹ and the sign is on their boundary traces. A geometric collar,
the C¹ trace realization, conforming nodal data and qualitative strong
membership of each eigenmode are still required. -/
theorem physical_optimal {lo hi : G} (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : ∀ᵐ x ∂baseVol T, O.val lo x ≤ O.val hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → O.trace lo ≤ 0 ∧ 0 ≤ O.trace hi)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ boxOf (baseVol T) (O.val lo) (O.val hi)) (hw : w ∈ boxOf (baseVol T) (O.val lo) (O.val hi))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S (D.injective P.factor)).J) u μ)
      (boxOf (baseVol T) (O.val lo) (O.val hi)) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S (D.injective P.factor)).J (gridSpace B S (D.injective P.factor) γ M L.trial)) u μ)
      (boxOf (baseVol T) (O.val lo) (O.val hi)) w) :
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M L.trial
    let r := rateFactor s γ (linearSize (costFactor A) C d N * κ) B.c Q *
      countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) z + B.size (1-s) u)
    let c := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ c * r ∧
      ‖discrete J V w - state J z‖ ≤ ((B.embed s)^2 * c + 1) * r := by
  let _ := O.lattice
  exact optimal_grid (L.coordinates P hh) S (D.injective P.factor) (O.data D hl P.factor)
    (lo := lo) (hi := hi) (L.horizontal P hh hp hell modes) diam height grade layers hq number
    hab hm sign hu hz hw first second

#print axioms physical_optimal

end NonLocalLib.Application.I6.Graded.Fifth
