module
public import NonLocalLib.Application.I6ProjectedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · separate auxiliary adjoints for the cell control proof
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Mesh
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable [CompleteSpace H] [CompleteSpace F] [CompleteSpace E]
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {W : Submodule ℝ H} [W.HasOrthogonalProjection]
    {D : Slab B E s Y} (G : Mesh D U V γ M L)

include G in
-- claim: I6-t5-16@1
/-- For (5.26)–(5.27), use the semidiscrete state with data r for Q,
and the continuous state with the same data for R. The projected argument
estimates their difference. The fully discrete load is w, a third datum. -/
theorem auxiliary_errors {k N Q : ℝ} {n : ℕ} (hk : 0 < k)
    (hw : U.map B.inc.toLinearMap ≤ W) (iv : B.Inverse W (k*M))
    (hN : 0 < N) (hq : 0 ≤ Q) (count : N ≤ (Q*M)^(n+1))
    (u w : H) {r : H} (hr : B.sob (1-s) r R) :
    let val := discrete D.J V
    let Z := extension D.J V
    let q := Z (val r-u)
    let t := Z (state D.J r-u)
    let p := Z (val w-u)
    let A := projectionFactor s γ L B.c k Q * countRate Y (2*s) (1+s) N n * R
    ‖q-t‖ ≤ B.embed s * A ∧ ‖p-q‖ ≤ B.embed s * ((B.embed s)^2 * ‖w-r‖) ∧
      ⟪D.J p-D.J q,w-r⟫ = ‖val w-val r‖^2 := by
  have h₁ := G.projected_grid hk hw iv hN hq count hr
  rw [norm_sub_rev] at h₁
  have he (x y : H) : extension D.J V (x-u) - extension D.J V (y-u) =
      extension D.J V (x-y) := by rw [← map_sub,sub_sub_sub_cancel_right]
  dsimp only
  rw [he,he]
  refine ⟨(extension_bound D V _).trans
    (mul_le_mul_of_nonneg_left h₁ (B.embed_pos s).le),?_,?_⟩
  · apply (extension_bound D V _).trans
    rw [← map_sub]
    exact mul_le_mul_of_nonneg_left (((discrete D.J V).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (discrete_op D V) (norm_nonneg _))) (B.embed_pos s).le
  rw [← map_sub,he]
  change ⟪discrete D.J V (discrete D.J V w - discrete D.J V r),w-r⟫ = _
  have h := extension_symmetric D.J V (discrete D.J V w-discrete D.J V r) (w-r)
  refine h.trans ?_
  change ⟪discrete D.J V w-discrete D.J V r,discrete D.J V (w-r)⟫ = _
  rw [map_sub,real_inner_self_eq_norm_sq]

#print axioms auxiliary_errors

end NonLocalLib.Application.I6.Graded.Mesh
