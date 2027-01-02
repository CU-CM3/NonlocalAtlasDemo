module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Gradient and inverse estimates in the Bessel chart
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

variable [NeZero n]


def field (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1) (hp : 1 < p) :
    LpR n p →L[ℝ] LpV n p :=
  ∑ j, (insertV j).comp (control_D n hs hl hp j).extendP

def back (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1) (hp : 1 < p) :
    LpV n p →L[ℝ] LpR n p :=
  ∑ j, (control_inverse n hs hl hp j).extendP.comp (readV j)

variable (hs : 0 < s) (hl : s < 1) (hp : 1 < p)

theorem field_eq (u : LpR n p) : field n hs hl hp u = (chart n hs hl hp u).snd := by
  simp only [field,sum_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem inverse_bound (u : LpR n p) :
    ‖u‖ ≤ ‖smoothOp n p (show 0 < 2-s by linarith)‖ * ‖smoothOp n p hs u‖ +
      ‖back n hs hl hp‖ * ‖field n hs hl hp u‖ := by
  let T := smoothOp n p (show 0 < 2-s by linarith)
  have he : T (smoothOp n p hs u) + back n hs hl hp (field n hs hl hp u) = u := by
    rw [field_eq]
    simp only [back,sum_apply,ContinuousLinearMap.comp_apply]
    change recover n hs hl hp (unpack (Scale.assemble (graphMap n hs hl hp u))) = _
    rw [unpack_assemble]
    exact retract hs hl hp u
  refine le_trans (by rw [he] : ‖u‖ ≤ ‖T (smoothOp n p hs u) + back n hs hl hp (field n hs hl hp u)‖) ?_
  exact (norm_add_le _ _).trans (add_le_add (T.le_opNorm _) ((back n hs hl hp).le_opNorm _))

end NonLocalLib.Application.C9.Direct
