module

public import NonLocalLib.Application.E6ChangeEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A simultaneous solution family for Theorem 7.3

Every weighted energy test with compact C¹ boundary values is allowed,
with no separation or finite rank requirement on the test.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Clock

open E6TimePairing Spectral Module
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] {a b c : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {U V : ℝ≥0 → State E} {f g : State E}
    {φ : ℝ × E → ℝ}

open Layer

variable (E)

abbrev Data := {f : State E // MemLp (⇑f) ⊤ volume}

-- claim: E6-t7-3@1
/-- The entire family is fixed before selecting a pair of data for
comparison. Spatial and time values of the pressure are interpreted
almost everywhere in the trace class, as in Definition 3.2. -/
theorem family (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) :
    ∃ (U : Data E → ℝ≥0 → State E) (H : Data E → ℝ → Dir E hσ),
      (∀ f, Solution hσ m f.val (U f) (H f)) ∧
      ∀ f g (t : ℝ≥0), ‖Lp.posPart (U f t - U g t)‖ ≤ ‖Lp.posPart (f.val - g.val)‖ := by
  choose V hv hl using fun f : Data E => Initial.construction hσ hm f.val f.property
  choose H hH using fun f => produce hσ (hv f)
  exact ⟨fun f => speed (scale hσ) (V f),H,hH,fun f g _ => hl f _ _ (hv g) _⟩

#print axioms family

end Clock

end NonLocalLib.Application.E6Continue
