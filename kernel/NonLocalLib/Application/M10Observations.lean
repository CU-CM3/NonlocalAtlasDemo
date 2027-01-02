module

public import NonLocalLib.Application.M10Family
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M10, spatial means in three different Sobolev tests

The products carry the coordinate data of the Sobolev graphs. Their
projections onto the zeroth component are continuous. Tests on the
ambient products restrict to tests on those graphs.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

open SelectionLimit PhaseTests

def observe (d : ℕ) : Field d →L[ℝ] ℝ := innerSL ℝ (Const (prob d) 1)
def observe1 (d : ℕ) : Jet d →L[ℝ] ℝ := (observe d).comp (ContinuousLinearMap.fst _ _ _)
def observe2 (d : ℕ) : Jet2 d →L[ℝ] ℝ := (observe1 d).comp (ContinuousLinearMap.fst _ _ _)

theorem observe_const (d : ℕ) (s : ℝ) : observe d (Const (prob d) s) = s := by
  change ⟪Const (prob d) 1,Const (prob d) s⟫ = _
  rw [real_inner_comm,← mean_pair,mean_const]

def value (d : ℕ) (ε : ℝ) := Const (prob d) (side ε)
def chem (d : ℕ) (ε : ℝ) : Jet d := (value d ε,0)
def chem2 (d : ℕ) (ε : ℝ) : Jet2 d := (chem d ε,0)

theorem representatives (d : ℕ) (ε : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (⇑(line p (value d ε)) =ᵐ[time 1] (path d ε).q) ∧
    (⇑(line p (chem d ε)) =ᵐ[time 1] fun t => ((path d ε).m t,(path d ε).dm t)) ∧
    (⇑(line p (chem2 d ε)) =ᵐ[time 1] fun t => (((path d ε).m t,(path d ε).dm t),0)) ∧
    ∀ t, Second ((path d ε).dm t) 0 :=
  ⟨line_ae _ _,line_ae _ _,line_ae _ _,fun _ => second_zero⟩

def NoWeak (d : ℕ) : Prop :=
  (¬ ∃ v, weakLimit (fun ε => line 2 (chem d ε)) v) ∧
  (¬ ∃ v, weakLimit (fun ε => line 2 (value d ε)) v)

def NoStronger (d : ℕ) : Prop :=
  (¬ ∃ v, starLimit (fun ε => line ∞ (chem d ε)) v) ∧
  (¬ ∃ v, starLimit (fun ε => line ∞ (value d ε)) v) ∧
  (¬ ∃ v, weakLimit (fun ε => line 2 (chem2 d ε)) v)

theorem obstruction (d : ℕ) : NoWeak d :=
  ⟨no_weak (observe1 d) (fun _ => observe_const d _),
    no_weak (observe d) (fun _ => observe_const d _)⟩

theorem stronger_obstruction (d : ℕ) : NoStronger d :=
  ⟨no_star (observe1 d) (fun _ => observe_const d _),
    no_star (observe d) (fun _ => observe_const d _),
    no_weak (observe2 d) (fun _ => observe_const d _)⟩

end NonLocalLib.Application.M10.Flow
