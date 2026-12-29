module
public import NonLocalLib.Application.I6PhysicalWeak
public import NonLocalLib.Application.I6ProjectedControl
public import NonLocalLib.Application.I6Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · minimization over state-control pairs for the physical operator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Form
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

variable (D : Form T B A)
open Cylinder
local notation "H₀" => Lp ℝ 2 (baseVol T)
local notation "Z₀" => Space F (Lp ℝ 2 (baseVol T)) Y

variable [CompleteSpace F] {S : Scale s Y}
local notation "E₀" => Cylinder.energy B S

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational Mesh
variable {μ : ℝ} {K₀ : Set (Lp ℝ 2 (baseVol T))} {target r : Lp ℝ 2 (baseVol T)}
  {v : Cylinder.energy B S}

theorem continuous_minimum (ha : 1 ≤ A) (hsym : D.Symmetric) :
    let J := (cylinder B S (D.injective ha)).J
    Optimal (D.StateEquation S) J K₀ target μ v r ↔
      r ∈ K₀ ∧ v = J.adjoint r ∧
        IsMinOn (NonLocalLib.Kernel.Optimality.cost (state J) target μ) K₀ r :=
  optimal_iff_reduced (D.StateEquation S) (cylinder B S (D.injective ha)).J
    (cylinder B S (D.injective ha)).J.adjoint (D.state_iff ha hsym) K₀ target μ v r

theorem grid_minimum (ha : 1 ≤ A) (hsym : D.Symmetric)
    (V : Submodule ℝ E₀) [V.HasOrthogonalProjection] :
    let J := (cylinder B S (D.injective ha)).J
    Optimal (D.DiscreteEquation S V) J K₀ target μ v r ↔
      r ∈ K₀ ∧ v = extension J V r ∧
        IsMinOn (NonLocalLib.Kernel.Optimality.cost (discrete J V) target μ) K₀ r :=
  optimal_iff_reduced (D.DiscreteEquation S V) (cylinder B S (D.injective ha)).J
    (extension (cylinder B S (D.injective ha)).J V) (D.discrete_iff ha hsym V) K₀ target μ v r

/-- Pairwise optimality includes test functions with the appropriate
boundary conditions in both the state and adjoint problems. -/
theorem both_systems (ha : 1 ≤ A) (hsym : D.Symmetric)
    (V : Submodule ℝ E₀) [V.HasOrthogonalProjection] (Y₀ : Set H₀)
    (hK : K₀.Nonempty) (cK : IsClosed K₀) (vK : Convex ℝ K₀)
    (hY : Y₀.Nonempty) (cY : IsClosed Y₀) (vY : Convex ℝ Y₀) (hμ : 0 < μ) :
    let J := (cylinder B S (D.injective ha)).J
    System (D.StateEquation S) J K₀ target μ ∧ System (D.DiscreteEquation S V) J Y₀ target μ :=
  ⟨pair_system (D.StateEquation S) (cylinder B S (D.injective ha)).J
    (cylinder B S (D.injective ha)).J.adjoint (D.state_iff ha hsym)
    (Mesh.symmetric (cylinder B S (D.injective ha)).J) hK cK vK target hμ,
   pair_system (D.DiscreteEquation S V) (cylinder B S (D.injective ha)).J
    (extension (cylinder B S (D.injective ha)).J V) (D.discrete_iff ha hsym V)
    (extension_symmetric (cylinder B S (D.injective ha)).J V) hY cY vY target hμ⟩

#print axioms continuous_minimum
#print axioms grid_minimum
#print axioms both_systems

end NonLocalLib.Application.I6.Graded.Fifth.Form
