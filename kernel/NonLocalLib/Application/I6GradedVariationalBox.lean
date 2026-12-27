module

public import NonLocalLib.Application.I6GradedStateBox
public import NonLocalLib.Application.I6GradedOptimalOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable obstacle bounds for the variational discretization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s a b : ℝ}
variable {Y : ℝ}
variable {M : ℕ} {γ : ℝ}

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {X F E G Tr : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup Tr] [Module ℝ Tr] [Lattice Tr]
    {B : Base (Lp ℝ 2 ν) F}

open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ Z : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Z]
    {U : Submodule ℝ F} {W : Submodule ℝ (Lp ℝ 2 ν)}
    {T : Board d h C N ι σ}

namespace Coordinates
open Mesh NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
variable (P : Coordinates T B U W Z A ρ)
variable [CompleteSpace F] [CompleteSpace E]
    [U.HasOrthogonalProjection] {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {D : Slab B E s Y} {κ Q cells : ℝ}

variable (L : LatticeData B G Tr) {lo hi : G}
    {μ R₀ : ℝ} {z w u : Lp ℝ 2 ν}


-- claim: I6-t5-10@1
/-- Both truncated errors (5.15)–(5.16) for a variable box, starting
from minimizers. Control regularity is a consequence of stationarity
and of the ordinary trace and lattice structure. The same horizontal
regularity input as in the state comparison remains explicit. -/
theorem variational_comparison (reg : P.Regular) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (tensor : D.TensorSpace γ M U V)
    (hc : 0 < cells) (hq : 0 ≤ Q)
    (number : cells ≤ (Q*M)^(d+1)) (hab : ∀ᵐ x ∂ν, L.val lo x ≤ L.val hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → L.trace lo ≤ 0 ∧ 0 ≤ L.trace hi)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ boxOf ν (L.val lo) (L.val hi)) (hw : w ∈ boxOf ν (L.val lo) (L.val hi))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state D.J) u μ)
      (boxOf ν (L.val lo) (L.val hi)) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost (discrete D.J V) u μ)
      (boxOf ν (L.val lo) (L.val hi)) w) :
    let J := linearSize A C d N * κ
    let r := rateFactor s γ J B.c Q * countRate Y (2*s) (1+s) cells d *
      (B.size (1-s) z + B.size (1-s) u)
    let c := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ c * r ∧
      ‖discrete D.J V w - state D.J z‖ ≤ ((B.embed s)^2 * c + 1) * r := by
  have cl := boxOf_closed ν (L.val lo) (L.val hi)
  have cv := boxOf_convex ν (L.val lo) (L.val hi)
  have h₁ := (minimum_iff (state D.J) u μ cl cv hm hz).mp first
  have h₂ := (minimum_iff (discrete D.J V) u μ cl cv hm hw).mp second
  have mesh := P.grid (D:=D) (V:=V) (γ:=γ) (M:=M) reg diam height grade layers tensor
  have hr := L.admissible_order (D:=D) hab hm sign hu hz h₁
  have est := mesh.variational (n:=d) hc hq number hm hz hw h₁ h₂ hr hu.exact_norm.1
  exact est

#print axioms variational_comparison

end Coordinates

end NonLocalLib.Application.I6.Graded
