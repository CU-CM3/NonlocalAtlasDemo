module

public import NonLocalLib.Application.M10Branches
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M10, full-family and subsequence conclusions on pp. 635–636

The local limit triples are distinct. The conclusions concern what
follows from the listed hypotheses without adding uniqueness of the
local selection. They agree with the subsequence extractions in §4.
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

def Identified (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ ε, (⇑(line p (value d ε)) =ᵐ[time 1] (path d ε).q) ∧
    (⇑(line p (chem d ε)) =ᵐ[time 1] fun t => ((path d ε).m t,(path d ε).dm t)) ∧
    (⇑(line p (chem2 d ε)) =ᵐ[time 1] fun t => (((path d ε).m t,(path d ε).dm t),0)) ∧
    ∀ t, Second ((path d ε).dm t) 0

def LimitExample (d : ℕ) : Prop :=
  (Setting d ∧ ∃ ρ, Normal d ρ) ∧
  (∀ ρ, Normal d ρ → Data d ρ) ∧
  PhaseConvergence d ∧ Branches d ∧ SignCriterion d ∧ Identified d 2 ∧ NoWeak d

-- claim: M10-t2-2@2
/-- Even with unique nonlocal triples and strong phase convergence,
the auxiliary fields need not converge weakly along the full family.
Each sequence has a converging subsequence. Both signs are attained. -/
theorem local_branches (hd : d = 2 ∨ d = 3) : LimitExample d :=
  ⟨setting hd,fun _ h => data h,phase_limit d,branches d,sign_criterion d,
    fun _ => representatives _ _ _,obstruction d⟩

-- claim: M10-t2-4@2
/-- All initial selections in (2.20) and (2.23) satisfy the same bound.
The higher spatial regularity holds, yet neither auxiliary weak-star
limit nor the weak H² potential limit holds along all radii. -/
theorem regular_branches (hd : d = 2 ∨ d = 3) :
    LimitExample d ∧
    (∀ ρ, Normal d ρ → ∀ ε ∈ Ioo 0 1, EveryPotential (bond d ρ ε) (start d ε)) ∧
    (∀ ε, Strong (path d ε)) ∧ Identified d ∞ ∧ NoStronger d :=
  ⟨local_branches hd,fun ρ _ => (strong_data d ρ).1,fun _ => strong_steady _ _ _,
    fun _ => representatives _ _ _,stronger_obstruction d⟩

#print axioms local_branches
#print axioms regular_branches

end NonLocalLib.Application.M10.Flow
