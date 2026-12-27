module

public import NonLocalLib.Application.I6GradedControlDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control and Sobolev trace errors on a product grid with cellwise constant controls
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
    (P : Coordinates T B U (controlSpace ν parts) Z A ρ) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (L : LatticeData B G Tr) {lo hi : G} {κ Q μ R₀ : ℝ} {z w u : Lp ℝ 2 ν}

variable [IsFiniteMeasure ν]

-- claim: I6-t5-16@1
/-- Both errors on the constructed product grid. For the constant box,
the control space consists of all a.e. piecewise constants, including the
cell tests. Its finite dimension and closedness follow from the partition.
Horizontal inverse regularity, the lattice and coordinates are still inputs. -/
theorem cell_grid (reg : P.Regular) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : a ≤ b) (hl : ∀ᵐ x ∂ν, L.val lo x = a) (hh : ∀ᵐ x ∂ν, L.val hi x = b)
    (hm : 0 < μ) (sign : s ≤ 1/2 → L.trace lo ≤ 0 ∧ 0 ≤ L.trace hi)
    (hu : B.sob (1-s) u R₀) (mesh : Partition ν parts)
    (hz : z ∈ box ν a b) (hw : w ∈ box ν a b ∩ (controlSpace ν parts : Set (Lp ℝ 2 ν)))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S hinj).J) u μ)
      (box ν a b) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S hinj).J (gridSpace B S hinj γ M U)) u μ)
      (box ν a b ∩ (controlSpace ν parts : Set (Lp ℝ 2 ν))) w) :
    ∃ v : G, L.val v = z ∧ (s ≤ 1/2 → L.trace v = 0) ∧
    let J := (cylinder B S hinj).J
    let V := gridSpace B S hinj γ M U
    let K := (L.embedding S.order).choose
    let A₀ := totalFactor s γ (linearSize A C d N * κ) (meanSize A d * κ) μ B * (Q*K) *
      (countRate Y (2*s) 1 (cellNumber ι M) d * (‖v‖ + B.size (1-s) u))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧
      B.sob s (discrete J V w - state J z) ((B.embed s * D₀+1)*A₀) := by
  let : FiniteDimensional ℝ (controlSpace ν parts) := cell_finite mesh.controls
  exact P.cell_comparison L reg diam height grade layers
    (tensor_grid B S hinj grade layers U) (number_pos layers) (zero_le_one.trans hq)
    (number_le hq number) hab hl hh hm sign hu mesh.controls
    (Submodule.isClosed_of_finiteDimensional _) hz hw first second

#print axioms cell_grid

end Cylinder

end NonLocalLib.Application.I6.Graded
