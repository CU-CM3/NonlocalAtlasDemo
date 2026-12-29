module
public import NonLocalLib.Application.I6ProjectedControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · truncated and untruncated traces with the projected load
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
theorem projected_both {k N Q : ℝ} {n : ℕ} (hk : 0 < k)
    (hw : U.map B.inc.toLinearMap ≤ W) (iv : B.Inverse W (k*M))
    (hN : 0 < N) (hq : 0 ≤ Q) (count : N ≤ (Q*M)^(n+1))
    {r u : H} (hr : B.sob (1-s) r R) (hu : fractional B.basis B.e s r u) :
    let P := projectionFactor s γ L B.c k Q
    let e := countRate Y (2*s) (1+s) N n * R
    ‖state D.J r - discrete D.J V r‖ ≤ P * e ∧
    ((1+s)/((n:ℝ)+1)*Real.log N ≤ B.c*Y/2 →
      ‖u - discrete D.J V r‖ ≤ (Slab.tailFactor s B.c * B.embed (1-s)+P) * e) := by
  have h : ‖state D.J r - discrete D.J V r‖ ≤
      projectionFactor s γ L B.c k Q * countRate Y (2*s) (1+s) N n * R :=
    G.projected_grid hk hw iv hN hq count hr
  refine ⟨h.trans_eq (mul_assoc _ _ _),fun height => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub u (state D.J r) (discrete D.J V r)).trans
    ((add_le_add (D.tail_count hN G.height height hr hu) h).trans_eq (by ring))

omit [CompleteSpace H] [CompleteSpace F] [W.HasOrthogonalProjection] in
theorem scale_inverse {κ : ℝ} (iv : B.Inverse W (K/h)) (hd : h = κ/(M:ℝ)) :
    B.Inverse W (K/κ*M) := by
  rw [hd,div_div_eq_mul_div,mul_div_right_comm] at iv
  exact iv

#print axioms projected_both
#print axioms scale_inverse

end NonLocalLib.Application.I6.Graded.Mesh
