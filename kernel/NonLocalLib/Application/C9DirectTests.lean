module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectEuler
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Returning to compactly supported smooth tests and their physical gradients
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

variable {F : Space n → Space n → ℝ} {g φ : Space n → ℝ}
    {Q : Space n → Space n → Space n}


def tested (Ω : Set X) (s : ℝ) (Q : X → X → X) (g : X → ℝ) (z : Graph n p) :=
  ∀ v : X → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
    (∫ x, ⟪Q x (z.snd x),grad s v x⟫) = ∫ x in Ω, g x * v x

theorem smooth_tests (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    {z : Graph n p} (hz : solves Ω s Q g z) : tested Ω s Q g z := by
  intro v hd hc hv
  obtain ⟨y,hy,hy'⟩ := test_exists hs hl hp hd hc
  have hi : XS s y := subset_closure (show Test s y from ⟨v,hd,hc,hy,hy'⟩)
  have ho : zeroOff Ω y.fst := by
    filter_upwards [hy] with x hx h
    rw [hx]
    exact Classical.byContradiction fun h₁ => h (hv (subset_tsupport v h₁))
  refine Eq.trans ?_ ((hz y hi ho).2.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hy'] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=Ω) hy] with x hx
    rw [hx]

end NonLocalLib.Application.C9.Direct
