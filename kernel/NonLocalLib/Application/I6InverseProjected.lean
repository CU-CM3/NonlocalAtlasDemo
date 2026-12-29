module
public import NonLocalLib.Application.I6InverseSimplex
public import NonLocalLib.Application.I6PhysicalDual
public import NonLocalLib.Application.I6FifthState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · the actual L² projection on the simplicial bottom mesh
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.SimplexGrid
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
open scoped Classical
open Inverse Metric
variable {d N M : ℕ} {h C A ρ s Y γ K L R A₀ : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
  (G : SimplexGrid d h C N ι σ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol G.board)) F} {D : Form G.board B A} (U : Hats D)

include U in
theorem finite_base : FiniteDimensional ℝ G.space := by
  rw [← G.trial_exact U]
  exact Module.Finite.map _ _

open Cylinder
variable [CompleteSpace F] (S : Scale s Y)

-- claim: I6-t5-3@1
/-- Proposition 4.7 of [38] (v3) on the continuous P₁ trace in (5.7).
The space is exactly the bottom of the tensor product, and its projected
error satisfies the fractional inverse estimate. No H² regularity
assumption is used for this step. -/
theorem projected_cylinder (P : Fifth.Physical G.board A₀ ρ) (ha : 1 ≤ A)
    (hsym : D.Symmetric) (hl : h ≤ L) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    {r : Lp ℝ 2 (baseVol G.board)} {w u : energy B S}
    (hw : D.StateEquation S r w)
    (hu : D.DiscreteEquation S (gridSpace B S (D.injective ha) γ M U.trial) r u) :
    letI := G.finite_base U
    let J := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M U.trial
    let e := J (w-u)
    let p := G.space.starProjection e
    V.map J.toLinearMap = G.space ∧ p ∈ G.space ∧
    B.sob (1-s) p (coefficient d 1 A (1+C) L ^ (1-s) * h^(s-1) * ‖p‖) ∧
    (∃ z, D.StateEquation S p z ∧
      ‖p‖^2 = D.bilinear S (w-u) (z-V.starProjection z)) ∧
    ‖e‖^2 = ‖e-p‖^2 + ‖p‖^2 := by
  let _ := G.finite_base U
  refine ⟨G.trace_exact U S _ grade layers,?_⟩
  have ht := D.projected_problem ha hsym G.space _
    (coefficient_pos d 1 ha (1+C) (G.positive.trans_le hl)) (G.inverse U P ha hl) hw hu
  dsimp only at ht
  rw [path_bottom S] at ht
  exact ht

#print axioms finite_base
#print axioms projected_cylinder

end NonLocalLib.Application.I6.Graded.Fifth.SimplexGrid
