module

public import NonLocalLib.Application.M10Hypotheses
public import NonLocalLib.Application.M10Zero
public import NonLocalLib.Kernel.PhaseUnitTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M10, separating phase uniqueness from uniqueness of the triple

The printed uniqueness clause on p. 635 concerns the triple. We give
two different triples under the listed data hypotheses, classify all
solutions for that initial datum, and prove a sufficient uniqueness
condition for arbitrary initial fields. No general existence theorem or
stability estimate with different drifts is asserted here.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

def Setting (d : ℕ) : Prop :=
  (d = 2 ∨ d = 3) ∧ NoDrift d ∧ Nondecreasing Supports ∧
  (∀ r a, (∀ s b, Supports s b → 0 ≤ (a-b)*(r-s)) → Supports r a) ∧
  Supports 0 0 ∧ {r : ℝ | ∃ a, Supports r a} = univ ∧
  ConvexOn ℝ univ (fun x : ℝ => |x|) ∧ Continuous (fun x : ℝ => |x|) ∧
  (∀ x : ℝ, 0 ≤ |x|) ∧ LipschitzWith 1 (fun _ : ℝ => (0 : ℝ))

theorem setting (hd : d = 2 ∨ d = 3) : Setting d ∧ ∃ ρ, Normal d ρ :=
  ⟨⟨hd,no_drift d,graph_conditions⟩,samples (by omega)⟩

def Classification (K : Kernel d) : Prop :=
  (∀ a c e, Solution K a c → Solution K a e →
    EqOn c.u e.u (Icc 0 1) ∧ c.dm =ᵐ[time 1] e.dm ∧
    (∀ᵐ t ∂time 1, c.u t ≠ Const _ 0 → c.m t = e.m t ∧ c.q t = e.q t) ∧
    (mean a ≠ 0 → Same c e)) ∧
  (∀ s, Admissible s → Solution K (Const _ 0) (atRest d s)) ∧
  (∀ c, Solution K (Const _ 0) c → ∃ s, Admissible s ∧ Same c (atRest d s))

theorem classify (K : Kernel d) (hk : ∀ x y, 0 ≤ K x y) : Classification K := by
  refine ⟨?_,fun _ h => rest_solution K h,fun _ h => classify_rest hk h⟩
  intro a c e hc he
  obtain ⟨hu,hp,_⟩ := shift hk hc he
  exact ⟨hu,hp,shift_only_at_zero hk hc he,nonzero_mean hk hc he⟩

def Two (K : Kernel d) : Prop :=
  Initial K (Const _ 0) ∧
  Solution K (Const _ 0) (steady d 0 1) ∧ Solution K (Const _ 0) (steady d 0 (-1)) ∧
  ¬ Same (steady d 0 1) (steady d 0 (-1))

theorem two (K : Kernel d) : Two K :=
  ⟨init_const K 0,steady_solution K (AbsoluteGraph.zero.mpr (by norm_num)),
    steady_solution K (AbsoluteGraph.zero.mpr (by norm_num)),fun h =>
      distinct (μ := prob d) (by norm_num : (1:ℝ) ≠ -1) h.2.1⟩

-- claim: M10-t2-1@2
/-- Every positive radius admits distinct triples for the same datum,
even though all phases are unique. Only a vanishing phase at a time
can permit different choices there. -/
theorem phase_and_triple (hd : d = 2 ∨ d = 3) :
    (Setting d ∧ ∃ ρ, Normal d ρ) ∧
    ∀ ρ, Normal d ρ → ∀ ε, 0 < ε →
      Classification (bond d ρ ε) ∧ Two (bond d ρ ε) :=
  ⟨setting hd,fun _ hρ _ he => ⟨classify _ (hρ.positive he),two _⟩⟩

#print axioms phase_and_triple

end NonLocalLib.Application.M10.Flow
