module
public import NonLocalLib.Application.I6PhysicalWeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · projected dual load for the full cylinder operator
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

-- claim: I6-t5-3@1
/-- The argument of [38], v3, Proposition 4.7, with the form in I6 (4.3).
The adjoint sees the horizontal L² projection of the trace error. Only
a first-order inverse bound for the horizontal space is used. -/
theorem projected_problem (ha : 1 ≤ A) (hsym : D.Symmetric)
    (W : Submodule ℝ H₀) [W.HasOrthogonalProjection] (V : Submodule ℝ E₀)
    [V.HasOrthogonalProjection] (hK : 0 < K) (iv : B.Inverse W (K/h)) {r : H₀} {w u : E₀}
    (hw : D.StateEquation S r w) (hu : D.DiscreteEquation S V r u) :
    let e := path ((w-u) : Z₀) s 0
    let p := W.starProjection e
    p ∈ W ∧ B.sob (1-s) p (K^(1-s)*h^(s-1)*‖p‖) ∧
    (∃ z, D.StateEquation S p z ∧
      ‖p‖^2 = D.bilinear S (w-u) (z-V.starProjection z)) ∧
    ‖e‖^2 = ‖e-p‖^2 + ‖p‖^2 := by
  let G := cylinder B S (D.injective ha)
  have he : u = V.starProjection w := by
    rw [(D.state_iff ha hsym r w).mp hw]
    exact (D.discrete_iff ha hsym V r u).mp hu
  subst u
  dsimp only
  rw [path_bottom S]
  have ht := G.adjoint_projected W V w
  exact ⟨ht.1,Base.projected_inverse iv hK T.positive S.order (G.J (w-V.starProjection w)),
    ⟨_,(D.state_iff ha hsym _ _).mpr rfl,ht.2.2.1.trans (D.bilinear_eq ha hsym _ _).symm⟩,
    ht.2.2.2⟩

#print axioms projected_problem

end NonLocalLib.Application.I6.Graded.Fifth.Form
