module
public import NonLocalLib.Application.I6StatePairs
public import NonLocalLib.Application.I6PhysicalEstimate
public import NonLocalLib.Application.I6ProjectedBox
public import NonLocalLib.Application.I6FifthOptimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · both variational errors for physical minimizers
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

open Mesh Coordinates
variable {U : Submodule ℝ F} [FiniteDimensional ℝ U]
    {κ Q A₀ J μ a b R₀ : ℝ} {k : ℕ} [Nonempty ι]
    {r w t u : Lp ℝ 2 (baseVol T)} {y z : Cylinder.energy B S}

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  (O : Ordinary T τ G) {lo hi : G} {L₀ : ℝ}

-- claim: I6-t5-10@1
/-- Equations (5.15) and (5.16) from minimization over the continuous
and discrete state-control pairs. Both trace errors use the projected
adjoint. The horizontal Ritz approximation, trace realization and local
polynomial representatives are explicit inputs. -/
theorem variable_errors (P : Fifth.Physical T A₀ ρ) (ha : 1 ≤ A)
    (hsym : D.Symmetric) (hh : h ≤ A) (hj : 0 < J)
    (ball : ∀ i, ∃ x, Metric.closedBall x (h/J) ⊆ piece T i)
    (hp : U ≤ Inverse.polynomialSpace D k) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (ritz : B.Ritz U (L/M)) (hl : collars T τ L₀)
    (hab : ∀ᵐ x ∂baseVol T, O.val lo x ≤ O.val hi x) (hm : 0 < μ)
    (sign : s ≤ 1/2 → O.trace lo ≤ 0 ∧ 0 ≤ O.trace hi) (hu : B.sob (1-s) u R₀)
    (first : Optimal (D.StateEquation S) (cylinder B S (D.injective ha)).J
      (boxOf (baseVol T) (O.val lo) (O.val hi)) u μ y r)
    (second : Optimal (D.DiscreteEquation S (gridSpace B S (D.injective ha) γ M U))
      (cylinder B S (D.injective ha)).J (boxOf (baseVol T) (O.val lo) (O.val hi)) u μ z w) :
    let c := projectionFactor s γ L B.c (Inverse.coefficient d k A J A / κ) Q
    let e := c * countRate Y (2*s) (1+s) (cellNumber ι M) d *
      (B.size (1-s) r + B.size (1-s) u)
    let C₀ := controlFactor s (B.embed s) μ B
    ‖r-w‖ ≤ C₀ * e ∧
    ‖path (y : Z₀) s 0 - path (z : Z₀) s 0‖ ≤ ((B.embed s)^2 * C₀ + 1) * e := by
  have g : Mesh (cylinder B S (D.injective ha)) U
      (gridSpace B S (D.injective ha) γ M U) γ M L :=
    ⟨height,grade,layers,ritz,tensor_grid B S _ grade layers U⟩
  obtain ⟨hk,iv⟩ := D.grid_inverse P ha hh hj ball hp diam
  let _ := O.lattice
  let e := projectionFactor s γ L B.c (Inverse.coefficient d k A J A / κ) Q *
    countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) r+B.size (1-s) u)
  let C₀ := controlFactor s (B.embed s) μ B
  let E := fun a b : H₀ => ‖r-w‖ ≤ C₀*e ∧ ‖a-b‖ ≤ ((B.embed s)^2 * C₀ + 1)*e
  dsimp only
  rw [path_bottom S,path_bottom S]
  refine (cylinder B S (D.injective ha)).pair_transfer
    (gridSpace B S (D.injective ha) γ M U)
    (D.state_iff ha hsym) (D.discrete_iff ha hsym _) first second E ?_
  intro hr hw hmin hmin'
  have ht := g.projected_box (O.data D hl ha) (lo := lo) (hi := hi) hk iv
    (number_pos layers) (zero_le_one.trans hq) (number_le hq number)
    hab hm sign hu hr hw hmin hmin'
  exact ⟨ht.1,(norm_sub_rev _ _).trans_le ht.2⟩

#print axioms variable_errors

end NonLocalLib.Application.I6.Graded.Fifth.Form
