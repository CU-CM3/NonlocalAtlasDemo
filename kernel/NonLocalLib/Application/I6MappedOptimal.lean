module
public import NonLocalLib.Application.I6MappedBridge
public import NonLocalLib.Application.I6StatePairs
public import NonLocalLib.Application.I6ProjectedBox
public import NonLocalLib.Application.I6FifthOptimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · variational errors with a mapped bottom mesh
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

local notation "H₀" => Lp ℝ 2 (baseVol T)
open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (O : Ordinary T τ E) {lo hi : E} {L₀ μ : ℝ}

-- claim: I6-t5-10@1
/-- Both errors in the variational discretization with a mapped Q₁
base. Strong-load completeness and trace data remain explicit. The
same projected estimate applies to the state and adjoint loads. -/
theorem mapped_variable (P : Fifth.Physical T A ρ) (hsym : D.Symmetric) (hh : h ≤ A)
    (hp : BoundaryPicks T) (hell : Elliptic D) (ht : D.completeTests)
    (hj : 0 < J) (G : IsoGrid T (h/J)) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hl : collars T τ L₀) {r w u : Lp ℝ 2 (baseVol T)} {y z : Cylinder.energy B S}
    (hab : ∀ᵐ x ∂baseVol T, O.val lo x ≤ O.val hi x) (hm : 0 < μ)
    (sign : s ≤ 1/2 → O.trace lo ≤ 0 ∧ 0 ≤ O.trace hi) (hu : B.sob (1-s) u R)
    (first : Optimal (D.StateEquation S) (cylinder B S (D.injective P.factor)).J
      (boxOf (baseVol T) (O.val lo) (O.val hi)) u μ y r)
    (second : Optimal (D.DiscreteEquation S (gridSpace B S (D.injective P.factor) γ M U.trial))
      (cylinder B S (D.injective P.factor)).J (boxOf (baseVol T) (O.val lo) (O.val hi)) u μ z w) :
    let a := linearSize (costFactor A) C d N * κ
    let c := projectionFactor s γ a B.c (coefficient d d A J A / κ) Q
    let e := c * countRate Y (2*s) (1+s) (cellNumber ι M) d *
      (B.size (1-s) r + B.size (1-s) u)
    let C₀ := controlFactor s (B.embed s) μ B
    ‖r-w‖ ≤ C₀ * e ∧
    ‖path (y : Z₀) s 0 - path (z : Z₀) s 0‖ ≤ ((B.embed s)^2 * C₀ + 1) * e := by
  obtain ⟨hrz,hk,iv⟩ := U.base_estimates P hh hp hell ht hj G diam
  have g : Mesh (cylinder B S (D.injective P.factor)) U.trial
      (gridSpace B S (D.injective P.factor) γ M U.trial) γ M (linearSize (costFactor A) C d N * κ) :=
    ⟨height,grade,layers,hrz,tensor_grid B S _ grade layers U.trial⟩
  let _ := O.lattice
  let a := linearSize (costFactor A) C d N * κ
  let e := projectionFactor s γ a B.c (coefficient d d A J A / κ) Q *
    countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) r+B.size (1-s) u)
  let C₀ := controlFactor s (B.embed s) μ B
  let E₀ := fun t v : H₀ => ‖r-w‖ ≤ C₀*e ∧ ‖t-v‖ ≤ ((B.embed s)^2 * C₀ + 1)*e
  dsimp only
  rw [path_bottom S,path_bottom S]
  refine (cylinder B S (D.injective P.factor)).pair_transfer
    (gridSpace B S (D.injective P.factor) γ M U.trial)
    (D.state_iff P.factor hsym) (D.discrete_iff P.factor hsym _) first second E₀ ?_
  intro hr hw hmin hmin'
  have he := g.projected_box (O.data D hl P.factor) (lo := lo) (hi := hi) hk iv
    (number_pos layers) (zero_le_one.trans hq) (number_le hq number)
    hab hm sign hu hr hw hmin hmin'
  exact ⟨he.1,(norm_sub_rev _ _).trans_le he.2⟩

#print axioms mapped_variable

end NonLocalLib.Application.I6.Graded.Fifth.Hats
