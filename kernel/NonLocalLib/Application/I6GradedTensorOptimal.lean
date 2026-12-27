module

public import NonLocalLib.Application.I6GradedGridCount
public import NonLocalLib.Application.I6GradedVariationalBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous controls on the constructed graded product grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
variable {s a b Y γ : ℝ} {d N M : ℕ} {h C A ρ : ℝ}
    {ι σ Z : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Z]
    {X F G Tr : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup Tr] [Module ℝ Tr] [Lattice Tr]
    {B : Base (Lp ℝ 2 ν) F}
    {U : Submodule ℝ F} {W : Submodule ℝ (Lp ℝ 2 ν)}
    {T : Board d h C N ι σ} {parts : ι → Set X}
namespace Cylinder
open Mesh Coordinates
variable [CompleteSpace F] [FiniteDimensional ℝ U] [Nonempty ι]
    (P : Coordinates T B U W Z A ρ) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (L : LatticeData B G Tr) {lo hi : G} {κ Q μ R₀ : ℝ} {z w u : Lp ℝ 2 ν}

-- claim: I6-t5-10@1
/-- State and control error with the continuous variable box on the
weighted cylinder. Uses the actual tensor trial space. Domain realization
of the horizontal coordinates, inverse regularity and lattice remains open. -/
theorem optimal_grid (reg : P.Regular) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : ∀ᵐ x ∂ν, L.val lo x ≤ L.val hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → L.trace lo ≤ 0 ∧ 0 ≤ L.trace hi)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ boxOf ν (L.val lo) (L.val hi)) (hw : w ∈ boxOf ν (L.val lo) (L.val hi))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S hinj).J) u μ)
      (boxOf ν (L.val lo) (L.val hi)) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S hinj).J (gridSpace B S hinj γ M U)) u μ)
      (boxOf ν (L.val lo) (L.val hi)) w) :
    let J := (cylinder B S hinj).J
    let V := gridSpace B S hinj γ M U
    let r := rateFactor s γ (linearSize A C d N * κ) B.c Q *
      countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) z + B.size (1-s) u)
    let c := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ c * r ∧
      ‖discrete J V w - state J z‖ ≤ ((B.embed s)^2 * c + 1) * r :=
  P.variational_comparison L reg diam height grade layers
    (tensor_grid B S hinj grade layers U) (number_pos layers) (zero_le_one.trans hq)
    (number_le hq number) hab hm sign hu hz hw first second

#print axioms optimal_grid

end Cylinder

end NonLocalLib.Application.I6.Graded
