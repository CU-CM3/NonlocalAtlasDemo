module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectClass
public import NonLocalLib.Application.C9DirectExponents
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Attainment against every competitor in the original graph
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


def winner (Ω : Set X) (s : ℝ) (φ : X → ℝ) (F : X → X → ℝ) (g : X → ℝ)
    (z : Graph n p) :=
  prescribed Ω s φ z ∧ BesselRange s z.fst (ENNReal.ofReal p) ∧
    ∀ w : Graph n p, prescribed Ω s φ w → action Ω F g z ≤ action Ω F g w

theorem attains (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : allowed Ω s p g) (hF : Density volume p F)
    (hφ : BesselRange s φ (ENNReal.ofReal p)) :
    ∃ z : Graph n p, winner Ω s φ F g z := by
  obtain ⟨w,hw⟩ := datum hs hl hp hφ
  obtain ⟨L,hL⟩ := load_exists hs hl hp ho hb hg
  unfold represents at hL
  obtain ⟨u,hu,hmin⟩ := minimize hs hl hp hb hF w L
  have hz := (match_data (Ω:=Ω) hs hl hp hw u).mpr hu
  refine ⟨_,hz,graph_member hs hl hp hz,fun v hv => ?_⟩
  obtain ⟨a,rfl⟩ := (closure_eq hs hl hp).le hv.1
  rw [← energy_eq hl hp (L:=L) (hs:=hs) hL,← energy_eq hl hp (L:=L) (hs:=hs) hL]
  exact hmin a ((match_data hs hl hp hw a).mp hv)

end NonLocalLib.Application.C9.Direct
