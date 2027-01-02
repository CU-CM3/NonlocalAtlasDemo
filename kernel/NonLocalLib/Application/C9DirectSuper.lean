module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectMinimize
public import NonLocalLib.Application.C9MorreyRepresentative
public import NonLocalLib.Kernel.PowerMinimumLoad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Integrable body loads above the critical order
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


theorem super_load (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : (n:ℝ) < s*p) (hg : IntegrableOn f Ω) :
    ∃ L : LpR n p →L[ℝ] ℝ, represents Ω hs f L := by
  refine PowerMinimum.load Measure.restrict_le_self (smoothOp n p hs) f ?_
  obtain ⟨_,_,hm⟩ := Morrey.morrey_graph hs hl hp h
  intro u
  obtain ⟨v,hv,he,_⟩ := hm _ (chart_XS hs hl hp u)
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hv.continuousOn
  rw [state_eq hs hl hp]
  have hi : Integrable (fun x => f x * v x) (volume.restrict Ω) :=
    Integrable.mul_bdd hg hv.aestronglyMeasurable ((ae_restrict_mem ho.measurableSet).mono
      fun x hx => hC x (subset_closure hx))
  exact hi.congr ((ae_restrict_of_ae he).mono fun x hx => congrArg (f x * ·) hx)

end NonLocalLib.Application.C9.Direct
