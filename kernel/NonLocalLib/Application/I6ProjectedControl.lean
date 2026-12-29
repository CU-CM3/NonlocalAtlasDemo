module
public import NonLocalLib.Application.I6ProjectedMesh
public import NonLocalLib.Application.I6GradedVariational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · use the projected trace argument twice in the variational estimate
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

def projectionFactor (s γ L c k Q : ℝ) : ℝ :=
  let c₁ := firstFactor s γ L c
  ((1+L)^s+c₁*k^(1-s))*c₁*Q^(1+s)

include G

-- claim: I6-t5-10@1
/-- For (5.15)–(5.16), both consistency terms use the same projected
dual problem and the same horizontal inverse constant. The continuous
control and the target have their indicated spectral norm bounds. -/
theorem projected_variational {k N Q T μ : ℝ} {n : ℕ} (hk : 0 < k)
    (hw : U.map B.inc.toLinearMap ≤ W) (iv : B.Inverse W (k*M))
    (hN : 0 < N) (hq : 0 ≤ Q) (count : N ≤ (Q*M)^(n+1)) (hμ : 0 < μ)
    {Z : Set H} {z w u : H} (hz : z ∈ Z) (hw' : w ∈ Z)
    (first : Stationary (state D.J) u μ Z z)
    (second : Stationary (discrete D.J V) u μ Z w)
    (hr : B.sob (1-s) z R) (ht : B.sob (1-s) u T) :
    let P := projectionFactor s γ L B.c k Q * countRate Y (2*s) (1+s) N n * (R+T)
    let C := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ C * P ∧
      ‖discrete D.J V w - state D.J z‖ ≤ ((B.embed s)^2 * C + 1) * P := by
  have hp := G.projected_grid hk hw iv hN hq count (hr.mono (le_add_of_nonneg_right ht.1))
  have hd := G.projected_grid hk hw iv hN hq count (adjoint_data D hr ht)
  rw [norm_sub_rev] at hp hd
  refine compare_controls (symmetric _) (extension_symmetric D.J V)
    hμ hz hw' first second ((norm_nonneg _).trans hp) (zero_le_one.trans (data_pos B s))
    (discrete_op D V) hp ?_
  exact hd.trans_eq (by unfold projectionFactor; ring)

#print axioms projected_variational

end NonLocalLib.Application.I6.Graded.Mesh
