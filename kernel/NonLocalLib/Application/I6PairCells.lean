module
public import NonLocalLib.Application.I6PhysicalMinima
public import NonLocalLib.Application.I6StatePairs
public import NonLocalLib.Application.I6FifthCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · physical control pairs and the spectral state norm in (5.29)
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

open Mesh Coordinates NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable [Fintype σ] [Nonempty ι] {τ : Measure (Plane d)} [IsFiniteMeasure τ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {κ Q μ a b L₀ : ℝ} {u r w : Lp ℝ 2 (baseVol T)} {y z : Cylinder.energy B S}
    (U : Hats D) (O : Ordinary T τ G)

-- claim: I6-t5-16@1
/-- From the two physical minimization problems to (5.28) and (5.29).
The continuous and cellwise controls run over different sets. The
second estimate retains membership as well as the fractional norm
bound. Horizontal mode regularity is still specified separately. -/
theorem cell_pair_errors (P : Fifth.Physical T A ρ) (hsym : D.Symmetric) (hh : h ≤ A)
    (hp : BoundaryPicks T) (hell : Elliptic D) (modes : ∀ i, B.mode i ∈ D.strong)
    (hl : collars T τ L₀) (diam : h = κ/(M:ℝ)) (height : 1 ≤ Y)
    (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : a ≤ b) (hm : 0 < μ) (sign : s ≤ 1/2 → a ≤ 0 ∧ 0 ≤ b)
    (hu : B.sob (1-s) u R)
    (first : Optimal (D.StateEquation S) (cylinder B S (D.injective P.factor)).J
      (box (baseVol T) a b) u μ y r)
    (second : Optimal (D.DiscreteEquation S (gridSpace B S (D.injective P.factor) γ M U.trial))
      (cylinder B S (D.injective P.factor)).J (discreteBox T a b) u μ z w) :
    ∃ v : G, O.val v = r ∧ (s ≤ 1/2 → O.trace v = 0) ∧
    let E := totalFactor s γ (linearSize (costFactor A) C d N * κ)
      (meanSize (costFactor A) d * κ) μ B * (Q * O.param B s) *
      (countRate Y (2*s) 1 (cellNumber ι M) d * (‖v‖ + B.size (1-s) u))
    let c := cellFactor₀ μ (B.embed s)
    ‖r-w‖ ≤ c * E ∧
      B.sob s (path (y : Z₀) s 0 - path (z : Z₀) s 0) ((B.embed s * c+1)*E) := by
  let J := (cylinder B S (D.injective P.factor)).J
  let V := gridSpace B S (D.injective P.factor) γ M U.trial
  let E := fun v : G => totalFactor s γ (linearSize (costFactor A) C d N * κ)
    (meanSize (costFactor A) d * κ) μ B * (Q * O.param B s) *
    (countRate Y (2*s) 1 (cellNumber ι M) d * (‖v‖ + B.size (1-s) u))
  let c := cellFactor₀ μ (B.embed s)
  let P₀ := fun l m : H₀ => ∃ v : G, O.val v = r ∧ (s ≤ 1/2 → O.trace v = 0) ∧
    ‖r-w‖ ≤ c * E v ∧ B.sob s (l-m) ((B.embed s * c+1)*E v)
  have h₀ : P₀ (J y) (J z) := by
    refine (cylinder B S (D.injective P.factor)).pair_transfer V
      (D.state_iff P.factor hsym) (D.discrete_iff P.factor hsym V) first second P₀ ?_
    intro hr hw hf hs
    obtain ⟨v,hv,ht,hc,hb⟩ := physical_cells P hh hp hell modes U S O hl
      diam height grade layers hq number hab hm sign hu hr hw hf hs
    refine ⟨v,hv,ht,(norm_sub_rev r w).trans_le hc, hb.1,fun I => ?_⟩
    rw [← neg_sub (discrete J V w) (state J r)]
    simp_rw [inner_neg_right,neg_sq]
    exact hb.2 I
  simp_rw [path_bottom S]
  exact h₀

#print axioms cell_pair_errors

end NonLocalLib.Application.I6.Graded.Fifth.Form
