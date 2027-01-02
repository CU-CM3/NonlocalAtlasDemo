module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectRange
public import NonLocalLib.Application.C9DirectBound
public import NonLocalLib.Kernel.PowerMinimumDirect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · The minimizing Bessel parameter with an actual body force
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


open PowerMinimum

def action (Ω : Set X) (F : X → X → ℝ) (g : X → ℝ) (z : Graph n p) :=
  value F z.snd - ∫ x in Ω, g x * z.fst x

def represents (Ω : Set X) (hs : 0 < s) (g : X → ℝ) (L : LpR n p →L[ℝ] ℝ) :=
  ∀ u, L u = ∫ x in Ω, g x * smoothOp n p hs u x

variable {F : Space n → Space n → ℝ} {g : Space n → ℝ}
    {L : LpR n p →L[ℝ] ℝ}

theorem energy_eq {hs : 0 < s} (hl : s < 1) (hp : 1 < p)
    (hL : represents Ω hs g L) (u : LpR n p) :
    PowerMinimum.energy F (field n hs hl hp) L u = action Ω F g (chart n hs hl hp u) := by
  rw [PowerMinimum.energy,action,field_eq,hL u,state_eq hs hl hp]

theorem minimize (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hb : Bornology.IsBounded Ω) (hF : Density volume p F)
    (φ : LpR n p) (L : LpR n p →L[ℝ] ℝ) :
    ∃ u ∈ boundary Ω hs φ, ∀ v ∈ boundary Ω hs φ,
      PowerMinimum.energy F (field n hs hl hp) L u ≤ PowerMinimum.energy F (field n hs hl hp) L v := by
  obtain ⟨M,D,hM,_,h⟩ := parameter_bound hs hl hp hb φ
  exact PowerMinimum.minimum hp hF _ _ hM h ⟨φ,belongs _ _ _⟩
    (boundary_convex Ω hs φ) (boundary_closed Ω hs φ)

end NonLocalLib.Application.C9.Direct
