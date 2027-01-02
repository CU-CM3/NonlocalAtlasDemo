module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectBelow
public import NonLocalLib.Application.C9DirectFlux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · A single exterior problem failing both conclusions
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


open Escape

theorem failure (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1) (hp : p.HolderConjugate q) :
    let Ω := exterior n
    let g := load (n:=n) s q
    IsOpen Ω ∧ ¬ Bornology.IsBounded Ω ∧
    admissible Ω s p g ∧ BesselRange s (0 : Space n → ℝ) (ENNReal.ofReal p) ∧
    Density volume p (purePower (n:=n) p) ∧
    spatialDerivative (purePower (n:=n) p) (flux p) ∧
    (∀ x : Space n, ContDiff ℝ 1 (purePower p x)) ∧
    (∀ x z : Space n, ‖flux p x z‖ = p * ‖z‖^(p-1)) ∧
    (∀ B : ℝ, ∃ z : Graph n p, prescribed Ω s 0 z ∧ action Ω (purePower p) g z < B) ∧
    (∀ z : Graph n p, ¬ tested Ω s (flux p) g z) := by
  obtain ⟨ho,hg,hm,hq⟩ := both (n:=n) hs hl hp
  have h := exp_gt hp
  have hb := below hs hl h hm
  have ha : admissible (exterior n) s p (load s q) :=
    ⟨q,_,le_rfl,hg.restrict _,Or.inl hp⟩
  have hz : BesselRange s (0 : Space n → ℝ) (ENNReal.ofReal p) := by
    obtain ⟨u,hu,he⟩ := chart_bessel (n:=n) hs hl h 0
    rw [← state_eq hs hl h,map_zero] at he
    exact ⟨u,hu,(Lp.coeFn_zero _ _ _).symm.trans he⟩
  refine ⟨ho,?_,ha,hz,pure_density n h,(pure_diff n h).1,(pure_diff n h).2,flux_norm h,
    hb,no_power_equation hp hq⟩
  intro hd
  obtain ⟨z,_,_,hmin⟩ := attains hs hl h ho hd (Or.inl ha) (pure_density n h) hz
  obtain ⟨v,hv,hlt⟩ := hb (action (exterior n) (purePower p) (load s q) z)
  exact hlt.not_ge (hmin v hv)

end NonLocalLib.Application.C9.Direct
