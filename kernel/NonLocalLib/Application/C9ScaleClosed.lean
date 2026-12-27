module

public import NonLocalLib.Application.C9ScaleLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A closed graph range with a continuous left inverse on all of Lp
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}

variable [Fact (1 ≤ ENNReal.ofReal r)]

variable [NeZero n]


abbrev Coordinates (n : ℕ) (r : ℝ) := LpR n r × (Fin n → LpR n r)

def graphMap (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1)
    (hr : 1 < r) (U : LpR n r) : Coordinates n r :=
  (smoothOp n r hs U,fun j => (control_D n hs hl hr j).extendP U)

def recover (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1)
    (hr : 1 < r) (z : Coordinates n r) : LpR n r :=
  smoothOp n r (show 0 < 2-s by linarith) z.1 +
    ∑ j, (control_inverse n hs hl hr j).extendP (z.2 j)

theorem chart_cont (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    Continuous (graphMap n hs hl hr) := by unfold graphMap; fun_prop

theorem recover_cont (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    Continuous (recover n hs hl hr) := by unfold recover; fun_prop

theorem invert_pack (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (hu : InP r U) :
    recover n hs hl hr (graphMap n hs hl hr (packP U hu)) = packP U hu := by
  simp only [recover,graphMap,smooth_pack _ hr.le,Controlled.on_pack]
  let W := J n (2-s) (J n s U)
  let A := fun j => inverseD s j (componentD s j U)
  have hW : InP r W := (bessel_le n (show 0 < 2-s by linarith) hr.le _
    (bessel_le n hs hr.le U hu).1).1
  have hA : ∀ j, InP r (A j) :=
    fun j => (control_inverse n hs hl hr j).mem ((control_D n hs hl hr j).mem hu)
  change packP W hW + (∑ j, packP (A j) (hA j)) = _
  have e : U = W + ∑ j, A j := (inverse hs hl U).symm
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (packP W hW) (∑ j, packP (A j) (hA j)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j => packP (A j) (hA j)),pack_ae U hu,pack_ae W hW,
    ae_all_iff.mpr (fun j => pack_ae (A j) (hA j)),Lp.coeFn_add W (∑ j, A j),
    Lp.coeFn_fun_finsetSum Finset.univ A] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1,Pi.add_apply,h2,h3,h4,e,h6,Pi.add_apply,h7]
  simp only [h5]

theorem retract (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    Function.LeftInverse (recover n hs hl hr) (graphMap n hs hl hr) := by
  intro Z
  refine (inclusion_dense n r).induction_on (p:=fun v =>
    recover n hs hl hr (graphMap n hs hl hr v) = v) Z
    (isClosed_eq ((recover_cont hs hl hr).comp (chart_cont hs hl hr)) continuous_id) ?_
  intro V
  exact invert_pack hs hl hr (U:=V.val) V.property

theorem closed (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    IsClosed (Set.range (graphMap n hs hl hr)) := by
  have he : Set.range (graphMap n hs hl hr) =
      {z | graphMap n hs hl hr (recover n hs hl hr z) = z} := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact congrArg _ (retract hs hl hr w)
    exact fun h => ⟨recover n hs hl hr z,h⟩
  rw [he]
  exact isClosed_eq ((chart_cont hs hl hr).comp (recover_cont hs hl hr)) continuous_id

#print axioms closed

end NonLocalLib.Application.C9.Scale
