module

public import NonLocalLib.Application.I6FifthInjection
public import NonLocalLib.Application.I6FifthDense
public import NonLocalLib.Application.I6GradedTensorState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The prescribed-state bound over the physical mesh and graded cylinder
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

instance trial_finite (L : Hats D) : FiniteDimensional ℝ L.trial := L.finite

include hh hp hell modes in
-- claim: I6-t5-3@1
/-- The comparison of the full and truncated traces now uses volume
on the interior of a polyhedral mesh. The supplied elements are
conforming nodal hats. The extra qualitative condition on the
individual eigenmodes remains separate from estimate (3.3). -/
theorem physical_state (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    {x u : Lp ℝ 2 (baseVol T)} {R₀ : ℝ} (hx : B.sob (1-s) x R₀)
    (hu : fractional B.basis B.e s x u) :
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M L.trial
    let K := linearSize (costFactor A) C d N * κ
    let R := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) x
    ‖state J x - discrete J V x‖ ≤ rateFactor s γ K B.c Q * R ∧
    ((1+s)/((d:ℝ)+1) * Real.log (cellNumber ι M) ≤ B.c * Y / 2 →
      ‖u - discrete J V x‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ K B.c Q) * R) :=
  state_grid (L.coordinates P hh) S (D.injective P.factor)
    (L.horizontal P hh hp hell modes) diam height grade layers hq number hx hu

#print axioms physical_state

end NonLocalLib.Application.I6.Graded.Fifth
