module
public import NonLocalLib.Application.I6DefectMesh
public import NonLocalLib.Application.I6FifthState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The state estimate with the exceptional load term retained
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
    (hell : Elliptic D) (L : Hats D) {U : Submodule ℝ F} [FiniteDimensional ℝ U]
    (hs : L.trial ≤ U) (S : Scale s Y)

include hh hp hell hs in
-- claim: I6-t5-3@1
/-- Trace bounds for the original horizontal space (take U equal
to the nodal trial) or a containing finite-dimensional space. The
quantity gridCost retains the term M times the exceptional error.
Thus the original uniform rate is conditional on controlling that term. -/
theorem defect_state (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    {x u : Lp ℝ 2 (baseVol T)} {R₀ : ℝ} (hx : B.sob (1-s) x R₀)
    (hu : fractional B.basis B.e s x u) :
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M U
    let K := Hats.gridCost D U κ M
    let R := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) x
    ‖state J x - discrete J V x‖ ≤ rateFactor s γ K B.c Q * R ∧
    ((1+s)/((d:ℝ)+1) * Real.log (cellNumber ι M) ≤ B.c * Y / 2 →
      ‖u - discrete J V x‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ K B.c Q) * R) := by
  have mesh := L.defect_mesh P hh hp hell hs S diam height grade layers
  simpa only [mul_assoc] using mesh.both_traces (number_pos layers)
    (zero_le_one.trans hq) (number_le hq number) hx.exact_norm.1 hu

#print axioms defect_state

end NonLocalLib.Application.I6.Graded.Fifth
