module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectCounter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Theorems 1.17 and 1.18 with explicit domain and load hypotheses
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


open Escape (exterior)

-- claim: C9-t1-17@2
/-- Existence on every bounded open set, with an exterior problem whose
energy is unbounded below both on smooth tests and in the completed graph. -/
theorem minimum_and_exterior (hs : 0 < s) (hl : s < 1) (hp : p.HolderConjugate q) :
    (∀ (Ω : Set X) (φ g : X → ℝ) (F : X → X → ℝ),
      IsOpen Ω → Bornology.IsBounded Ω → allowed Ω s p g → Density volume p F →
      BesselRange s φ (ENNReal.ofReal p) → ∃ z : Graph n p, winner Ω s φ F g z) ∧
    (let Ω := exterior n
     let g := Escape.load (n:=n) s q
     IsOpen Ω ∧ ¬ Bornology.IsBounded Ω ∧ admissible Ω s p g ∧
       BesselRange s (0 : X → ℝ) (ENNReal.ofReal p) ∧ Density volume p (purePower (n:=n) p) ∧
       Escape.BrokenMinimum s p g ∧
       ∀ B : ℝ, ∃ z : Graph n p, prescribed Ω s 0 z ∧ action Ω (purePower p) g z < B) := by
  obtain ⟨ho,hb,ha,hz,hd,_,_,_,h,_⟩ := failure n hs hl hp
  exact ⟨fun _ _ _ _ => attains hs hl (exp_gt hp),ho,hb,ha,hz,hd,
    (Escape.both (n:=n) hs hl hp).2.2.1,h⟩

#print axioms minimum_and_exterior

-- claim: C9-t1-18@2
/-- The minimizing state satisfies the Euler equation in the full homogeneous
class, including the physical test gradients. The power law on the exterior
domain has no solution even to the smooth tests. -/
theorem equation_and_exterior (hs : 0 < s) (hl : s < 1) (hp : p.HolderConjugate q) :
    (∀ (Ω : Set X) (φ g : X → ℝ) (F : X → X → ℝ) (Q : X → X → X),
      IsOpen Ω → Bornology.IsBounded Ω → allowed Ω s p g → Density volume p F →
      spatialDerivative F Q → BesselRange s φ (ENNReal.ofReal p) →
      ∃ z : Graph n p, winner Ω s φ F g z ∧ solves Ω s Q g z ∧ tested Ω s Q g z) ∧
    (let Ω := exterior n
     let g := Escape.load (n:=n) s q
     IsOpen Ω ∧ ¬ Bornology.IsBounded Ω ∧ admissible Ω s p g ∧
       BesselRange s (0 : X → ℝ) (ENNReal.ofReal p) ∧ Density volume p (purePower (n:=n) p) ∧
       spatialDerivative (purePower (n:=n) p) (flux p) ∧
       (∀ x : X, ContDiff ℝ 1 (purePower p x)) ∧
       (∀ x z : X, ‖flux p x z‖ = p * ‖z‖^(p-1)) ∧
       ∀ z : Graph n p, ¬ tested Ω s (flux p) g z) := by
  obtain ⟨ho,hb,ha,hz,hd,he,hc,hn,_,h⟩ := failure n hs hl hp
  refine ⟨?_,ho,hb,ha,hz,hd,he,hc,hn,h⟩
  intro Ω φ g F Q hΩ hB hg hF hQ hφ
  obtain ⟨z,hw⟩ := attains hs hl (exp_gt hp) hΩ hB hg hF hφ
  have ht := euler hs hl (exp_gt hp) hΩ hB hg hF hQ hφ hw
  exact ⟨z,hw,ht,smooth_tests hs hl (exp_gt hp) ht⟩

#print axioms equation_and_exterior

end NonLocalLib.Application.C9.Direct
