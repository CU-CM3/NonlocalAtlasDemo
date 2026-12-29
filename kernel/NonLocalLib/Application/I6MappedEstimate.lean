module
public import NonLocalLib.Application.I6MappedBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · physical state errors on a mapped Q₁ grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Hats
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open Coordinates Inverse Mesh Cylinder
variable [CompleteSpace F] [Fintype σ] [Nonempty ι] {D : Form T B A} (U : Hats D)
    {J κ Q : ℝ} {S : Scale s Y}
local notation "Z₀" => Space F (Lp ℝ 2 (baseVol T)) Y

-- claim: I6-t5-3@1
/-- (5.8) and (5.9) with nonconstant Jacobians. The inverse and Ritz
inequalities are consequences, not inputs. The absence of a nonzero
annihilator of strong loads is required separately from (3.3). -/
theorem mapped_estimates (P : Fifth.Physical T A ρ) (hsym : D.Symmetric) (hh : h ≤ A)
    (hp : BoundaryPicks T) (hell : Elliptic D) (ht : D.completeTests)
    (hj : 0 < J) (G : IsoGrid T (h/J)) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    {r u : Lp ℝ 2 (baseVol T)} {y z : Cylinder.energy B S}
    (hr : B.sob (1-s) r R) (hu : fractional B.basis B.e s r u)
    (hy : D.StateEquation S r y)
    (hz : D.DiscreteEquation S (gridSpace B S (D.injective P.factor) γ M U.trial) r z) :
    let L₀ := linearSize (costFactor A) C d N * κ
    let c := projectionFactor s γ L₀ B.c (coefficient d d A J A / κ) Q
    let e := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) r
    let v := path (y : Z₀) s 0
    let vₕ := path (z : Z₀) s 0
    ‖v-vₕ‖ ≤ c*e ∧
    ((1+s)/((d:ℝ)+1)*Real.log (cellNumber ι M) ≤ B.c*Y/2 →
      ‖u-vₕ‖ ≤ (Slab.tailFactor s B.c * B.embed (1-s)+c)*e) := by
  obtain ⟨hrz,hk,iv⟩ := U.base_estimates P hh hp hell ht hj G diam
  have g : Mesh (cylinder B S (D.injective P.factor)) U.trial
      (gridSpace B S (D.injective P.factor) γ M U.trial) γ M (linearSize (costFactor A) C d N * κ) :=
    ⟨height,grade,layers,hrz,tensor_grid B S _ grade layers U.trial⟩
  have he := g.projected_both hk le_rfl iv (number_pos layers) (zero_le_one.trans hq)
    (number_le hq number) hr.exact_norm.1 hu
  dsimp only
  rw [path_bottom S,path_bottom S,(D.state_iff P.factor hsym r y).mp hy,
    (D.discrete_iff P.factor hsym _ r z).mp hz]
  exact he

#print axioms mapped_estimates

end NonLocalLib.Application.I6.Graded.Fifth.Hats
