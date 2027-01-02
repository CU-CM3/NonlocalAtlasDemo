module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectSuper
public import NonLocalLib.Application.C9DirectSuborder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Load exponents in the three Sobolev regimes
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


def allowed (Ω : Set X) (s p : ℝ) (g : X → ℝ) :=
  admissible Ω s p g ∨
    (s*p = n ∧ ∃ q : ℝ, 1 < q ∧ MemLp g (ENNReal.ofReal q) (volume.restrict Ω)) ∨
    ((n:ℝ) < s*p ∧ IntegrableOn g Ω)

theorem load_exists (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hg : allowed Ω s p f) :
    ∃ L : LpR n p →L[ℝ] ℝ, represents Ω hs f L := by
  rcases hg with h | ⟨h,q,hq,hg⟩ | ⟨h,hg⟩
  · exact body_load hs hl hp ho hb h
  · have := (Real.HolderConjugate.conjExponent hq).ennrealOfReal
    exact PowerMinimum.load Measure.restrict_le_self (smoothOp n p hs) f
      (fun u => hg.integrable_mul (critical_mem hs hl hp hb h q.conjExponent u))
  · exact super_load hs hl hp ho hb h hg

end NonLocalLib.Application.C9.Direct
