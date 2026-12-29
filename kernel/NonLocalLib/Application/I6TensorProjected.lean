module
public import NonLocalLib.Application.I6InverseTensor
public import NonLocalLib.Application.I6PhysicalDual
public import NonLocalLib.Application.I6FifthState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · projected dual problem for tensor-product Q₁ basis data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Inverse
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open NonLocalLib.Kernel.PolynomialSample Metric
variable {k l : ℕ} {f w : Plane d → ℝ} {g q : Plane d → Plane d}

open Cylinder
variable [Fintype σ] [CompleteSpace F] {D : Form T B A} (U : Hats D)
  (S : Scale s Y) {A₀ J κ Q : ℝ}

-- claim: I6-t5-3@1
/-- Cubical alternative in (5.5). Given conforming hats with the specified
affine-product formula and a common inradius scale, the base space used
for the inverse estimate is exactly the image of the tensor trace. -/
theorem tensor_projected (P : Fifth.Physical T A₀ ρ) (ha : 1 ≤ A)
    (hsym : D.Symmetric) (hl : h ≤ L) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hj : 0 < J) (ball : ∀ i, ∃ z, closedBall z (h/J) ⊆ piece T i)
    (W : Shapes T) (hw : ∀ i j, TensorHat (W.f i j))
    {r : Lp ℝ 2 (baseVol T)} {w u : energy B S} (hs : D.StateEquation S r w)
    (hu : D.DiscreteEquation S (gridSpace B S (D.injective ha) γ M U.trial) r u) :
    let J₀ := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M U.trial
    let W₀ := U.trial.map B.inc.toLinearMap
    let e := J₀ (w-u)
    let p := W₀.starProjection e
    V.map J₀.toLinearMap = W₀ ∧ p ∈ W₀ ∧
    B.sob (1-s) p (coefficient d d A J L ^ (1-s) * h^(s-1) * ‖p‖) ∧
    (∃ z, D.StateEquation S p z ∧
      ‖p‖^2 = D.bilinear S (w-u) (z-V.starProjection z)) ∧
    ‖e‖^2 = ‖e-p‖^2 + ‖p‖^2 := by
  refine ⟨product_trace _ (zero_lt_one.trans (grade_lower S.order grade)) layers _,?_⟩
  have hi := space_inverse P ha hj hl ball (tensor_subspace U W hw)
  have ht := D.projected_problem ha hsym (U.trial.map B.inc.toLinearMap) _
    (coefficient_pos d d ha J (T.positive.trans_le hl)) hi hs hu
  dsimp only at ht
  rw [path_bottom S] at ht
  exact ht

#print axioms tensor_projected

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
