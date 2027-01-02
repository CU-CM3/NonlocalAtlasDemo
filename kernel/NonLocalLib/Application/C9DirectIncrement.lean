module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectTranslate
public import NonLocalLib.Application.C9DirectPointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Lp increments on the completion of the test graph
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


theorem on_test (hs : 0 < s) (hl : s < 1) (h : X) {z : Graph n p} (hz : Test s z) :
    ‖translate p h z.fst - z.fst‖ ≤ coefficient s h * ‖z.snd‖ := by
  obtain ⟨f,hd,hc,he,hv⟩ := hz
  have := prob hs hl h
  refine by_mean (ν:=law s h) (coefficient_pos hs hl h).le hv ?_
  filter_upwards [Lp.coeFn_sub (translate p h z.fst) z.fst,translate_ae h z.fst,he,
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae he] with x ha hb hx hf
  rw [ha,Pi.sub_apply,hb,hx,show z.fst (x+h) = f (x+h) from hf]
  exact pointwise hs hl hd hc h x

theorem increment (hs : 0 < s) (hl : s < 1) (h : X) {z : Graph n p} (hz : XS s z) :
    ‖translate p h z.fst - z.fst‖ ≤ coefficient s h * ‖z.snd‖ := by
  let S : Set (Graph n p) := {w | ‖translate p h w.fst - w.fst‖ ≤ coefficient s h * ‖w.snd‖}
  have hc : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (t := S) (fun _ hw => on_test hs hl h hw) hc hz

end NonLocalLib.Application.C9.Direct
