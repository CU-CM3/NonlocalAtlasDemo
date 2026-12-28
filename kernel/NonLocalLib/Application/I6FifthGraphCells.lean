module

public import NonLocalLib.Application.I6FifthCells
public import NonLocalLib.Application.I6FifthSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two cell-control error bounds without a supplied trace or collar
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable [Fintype σ] {D : Form T B A}
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
open Mesh Coordinates Cylinder
variable [CompleteSpace F] [Nonempty ι] {s Y γ κ Q : ℝ} {M : ℕ}
    (P : Physical T A ρ) (hh : h ≤ A) (hp : BoundaryPicks T)
    (hell : Elliptic D) (modes : ∀ i, B.mode i ∈ D.strong)
    (L : Hats D) (S : Scale s Y)

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable [NeZero d] {μ R₀ a b : ℝ} {z w u : Lp ℝ 2 (baseVol T)}
    (G : LipschitzBase T)

include hh hp hell modes G in
-- claim: I6-t5-16@1
/-- Both fully discrete errors for constant box bounds. The H¹
representative, trace and low-order embedding are constructed from
the local graph definition of the domain. The mesh, form and
strong-domain inputs remain explicit. -/
theorem graph_cells (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : a ≤ b)
    (hm : 0 < μ) (sign : s ≤ 1/2 → a ≤ 0 ∧ 0 ≤ b)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ box (baseVol T) a b) (hw : w ∈ discreteBox T a b)
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S (D.injective P.factor)).J) u μ)
      (box (baseVol T) a b) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S (D.injective P.factor)).J (gridSpace B S (D.injective P.factor) γ M L.trial)) u μ)
      (discreteBox T a b) w) :
    ∃ v : HOne T, values T v = z ∧ (s ≤ 1/2 → G.ordinary.trace v = 0) ∧
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M L.trial
    let K := G.ordinary.param B s
    let A₀ := totalFactor s γ (linearSize (costFactor A) C d N * κ) (meanSize (costFactor A) d * κ) μ B * (Q*K) *
      (countRate Y (2*s) 1 (cellNumber ι M) d * (‖v‖ + B.size (1-s) u))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧
      B.sob s (discrete J V w - state J z) ((B.embed s * D₀+1)*A₀) := by
  exact physical_cells P hh hp hell modes L S G.ordinary G.geometric.family
    diam height grade layers hq number hab hm sign hu hz hw first second

#print axioms graph_cells

end NonLocalLib.Application.I6.Graded.Fifth
