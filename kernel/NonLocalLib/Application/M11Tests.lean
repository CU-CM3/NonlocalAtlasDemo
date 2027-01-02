module

public import NonLocalLib.Application.M11Data
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, one test for all three weak convergence statements

The spatial mean extends continuously to the ambient products of H¹
and the Neumann H² graph. Its time integral distinguishes both sequences
on an arbitrary nonempty bounded open set.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Limit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open AbsoluteGraph SelectionLimit PhaseTests

variable {d : ℕ} (D : Region d)

abbrev First (D : Region d) := Field D × Vector D
abbrev SecondOrder (D : Region d) := First D × Hess D

def firstTest : First D →L[ℝ] ℝ :=
  (FinitePhase.average (vol D)).comp (ContinuousLinearMap.fst _ _ _)

def secondTest : SecondOrder D →L[ℝ] ℝ :=
  (firstTest D).comp (ContinuousLinearMap.fst _ _ _)

def value (ε : ℝ) := Const (vol D) (side ε)
def chem (ε : ℝ) : First D := (value D ε,0)
def chem2 (ε : ℝ) : SecondOrder D := (chem D ε,0)

structure Failure : Prop where
  fields : ∀ ε, (⇑(line 2 (value D ε)) =ᵐ[time 1] (path D ε).q) ∧
    (⇑(line 2 (chem D ε)) =ᵐ[time 1] fun t => ((path D ε).m t,(path D ε).dm t)) ∧
    (⇑(line 2 (chem2 D ε)) =ᵐ[time 1] fun t => (((path D ε).m t,(path D ε).dm t),0)) ∧
    ∀ t, Neumann D ((path D ε).m t) ((path D ε).dm t) 0
  first : ¬ ∃ v, weakLimit (fun ε => line 2 (chem D ε)) v
  second : ¬ ∃ v, weakLimit (fun ε => line 2 (chem2 D ε)) v
  selection : ¬ ∃ v, weakLimit (fun ε => line 2 (value D ε)) v

theorem failure : Failure D :=
  ⟨fun _ => ⟨line_ae _ _,line_ae _ _,line_ae _ _,fun _ => neumann_constant D _⟩,
    no_weak (firstTest D) (fun _ => FinitePhase.on_const (vol D) _),
    no_weak (secondTest D) (fun _ => FinitePhase.on_const (vol D) _),
    no_weak (FinitePhase.average (vol D)) (fun _ => FinitePhase.on_const (vol D) _)⟩

theorem criterion_constant {u q : ℝ → ℝ}
    (h : ∀ᶠ ε in 𝓝[>] 0, u ε ≠ 0 ∧ Supports (u ε) (q ε)) :
    (∃ v, weakLimit (fun ε => line 2 (Const (vol D) (q ε))) v) ↔
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ ε in 𝓝[>] 0, q ε = s :=
  stabilizes (FinitePhase.average (vol D)) (Const (vol D)) (FinitePhase.on_const _) h

end NonLocalLib.Application.M11.Limit
