module

public import NonLocalLib.Application.I3FifthSpectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Detection on nonempty open sets

Use the already proved simultaneous vanishing theorem on the difference
of two supported distributions. The vanishing tests for the fractional
operator follow from the local dual norm, not from an injectivity input.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I3.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation Moment

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

theorem detect [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (ho : IsOpen W) (hne : W.Nonempty) {u : Data X}
    (hz : Off (realize s u) W) (hm : observe s W u = 0) : u = 0 := by
  have hf : FractionalOff (regular s u) s W := by
    intro φ hc ht
    rw [← pairing hs.le]
    exact observed_zero hm ⟨hc,ht⟩
  have h₀ := unique_continuation hs hs' (regular s u) ho hne hz hf
  apply realize_injective s
  rw [h₀]
  exact (map_zero (realizeL s (E := X))).symm

theorem distinguish [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (ho : IsOpen W) (hne : W.Nonempty) {u v : Data X}
    (hu : Off (realize s u) W) (hv : Off (realize s v) W)
    (hm : observe s W u = observe s W v) : u = v := by
  apply sub_eq_zero.mp
  apply detect hs hs' ho hne _ (by rw [map_sub,hm,sub_self])
  intro φ hc ht
  rw [← eval_apply,map_sub,eval_apply,eval_apply,hu _ hc ht,hv _ hc ht,sub_self]

theorem injective [NeZero n] (hs : 0 < s) (hs' : s < 1) (ho : IsOpen W)
    (hne : W.Nonempty) (hd : Disjoint U W) :
    Function.Injective (fromTrial s U W) := by
  intro u v he
  apply Subtype.ext
  exact distinguish hs hs' ho hne
    (fun _ hc ht => supported hd u ⟨hc,ht⟩)
    (fun _ hc ht => supported hd v ⟨hc,ht⟩) he

#print axioms detect
#print axioms injective

end NonLocalLib.Application.I3.Exterior
