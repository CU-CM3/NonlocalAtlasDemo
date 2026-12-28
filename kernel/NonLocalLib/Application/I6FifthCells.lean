module

public import NonLocalLib.Application.I6FifthState
public import NonLocalLib.Application.I6FifthConstant
public import NonLocalLib.Application.I6FifthProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fully discrete error estimate with cellwise controls on the physical mesh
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
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {J₀ μ R₀ a b : ℝ} {z w u : Lp ℝ 2 (baseVol T)}
    (O : Ordinary T τ G) (hl : collars T τ J₀)

include hh hp hell modes hl in
-- claim: I6-t5-16@1
/-- Both estimates of Theorem 5.16. The second uses the spectral
H^s norm. The only box data are the two constants and (when needed)
their scalar signs. The geometric and strong-domain inputs are explicit. -/
theorem physical_cells (diam : h = κ/(M:ℝ))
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
    ∃ v : G, O.val v = z ∧ (s ≤ 1/2 → O.trace v = 0) ∧
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M L.trial
    let K := O.param B s
    let A₀ := totalFactor s γ (linearSize (costFactor A) C d N * κ) (meanSize (costFactor A) d * κ) μ B * (Q*K) *
      (countRate Y (2*s) 1 (cellNumber ι M) d * (‖v‖ + B.size (1-s) u))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧
      B.sob s (discrete J V w - state J z) ((B.embed s * D₀+1)*A₀) := by
  let _ := O.lattice
  have h₀ := cell_grid (L.coordinates P hh) S (D.injective P.factor) (O.data D hl P.factor)
    (lo := O.fixed a) (hi := O.fixed b) (L.horizontal P hh hp hell modes) diam height grade
    layers hq number hab (O.fixed_value a) (O.fixed_value b) hm
    (fun hs => O.fixed_sign (sign hs)) hu P.partition hz hw first second
  rw [O.param_eq D hl P.factor S.order]
  exact h₀

#print axioms physical_cells

end NonLocalLib.Application.I6.Graded.Fifth
