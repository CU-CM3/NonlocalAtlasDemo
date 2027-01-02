module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectMinimize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Exact exterior conditions on the completed fractional gradient graph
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


def prescribed (Ω : Set X) (s : ℝ) (φ : X → ℝ) (z : Graph n p) :=
  XS s z ∧ ∀ᵐ x, x ∉ Ω → z.fst x = φ x

theorem datum (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hφ : BesselRange s φ (ENNReal.ofReal p)) :
    ∃ w : LpR n p, (smoothOp n p hs w : X → ℝ) =ᵐ[volume] φ := by
  obtain ⟨z,⟨hz,h⟩,_⟩ := (bessel_graph hs hl hp φ).mp hφ
  obtain ⟨w,rfl⟩ := (closure_eq hs hl hp).le hz
  refine ⟨w,?_⟩
  rw [state_eq hs hl hp]
  exact h

theorem match_data (hs : 0 < s) (hl : s < 1) (hp : 1 < p) {w : LpR n p}
    (hw : (smoothOp n p hs w : X → ℝ) =ᵐ[volume] φ) (u : LpR n p) :
    prescribed Ω s φ (chart n hs hl hp u) ↔ u ∈ boundary Ω hs w := by
  rw [prescribed,and_iff_right (chart_XS hs hl hp u)]
  change _ ↔ ∀ᵐ x, x ∉ Ω → smoothOp n p hs u x = smoothOp n p hs w x
  rw [state_eq hs hl hp u]
  constructor
  · intro h
    filter_upwards [hw,h] with x he hx h₁
    exact (hx h₁).trans he.symm
  · intro h
    filter_upwards [hw,h] with x he hx h₁
    exact (hx h₁).trans he

theorem graph_member (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    {z : Graph n p} (hz : prescribed Ω s φ z) :
    BesselRange s z.fst (ENNReal.ofReal p) := by
  obtain ⟨u,rfl⟩ := (closure_eq hs hl hp).le hz.1
  exact chart_bessel hs hl hp u

end NonLocalLib.Application.C9.Direct
