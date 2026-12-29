module
public import NonLocalLib.Kernel.Equator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection detects a nonzero measurable field in almost every direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

def visible (J : Set E) (b : E → E) (e : E) := {x ∈ J | ⟪b x,e⟫ ≠ 0}

variable {b : E → E}

theorem Covered.detect (h : Covered k J) (hd : finrank ℝ E = k+1) (hk : 0 < k)
    (hb : Measurable b) (hn : ∀ x ∈ J, b x ≠ 0) :
    ∀ᵐ e ∂directionMeasure k E, surface k E (J \ visible J b e.val) = 0 := by
  let := direction_sfinite hd
  let := h.sfinite hd
  have hm : MeasurableSet {p : E × Directions E | ⟪b p.1,p.2.val⟫ ≠ 0} := by
    have hi : Continuous (fun p : E × E => ⟪p.1,p.2⟫) := by fun_prop
    exact (measurableSet_eq_fun (hi.measurable.comp
      ((hb.comp measurable_fst).prodMk (measurable_subtypeVal.comp measurable_snd)))
        measurable_const).compl
  have ht : ∀ᵐ x ∂(surface k E).restrict J,
      ∀ᵐ e ∂directionMeasure k E, ⟪b x,e.val⟫ ≠ 0 := by
    filter_upwards [ae_restrict_mem h.borel] with x hx
    exact detected_direction hd hk (hn x hx)
  have hs : ∀ᵐ e ∂directionMeasure k E,
      ∀ᵐ x ∂(surface k E).restrict J, ⟪b x,e.val⟫ ≠ 0 :=
    (Measure.ae_ae_comm (p:=fun x (e : Directions E) => ⟪b x,e.val⟫ ≠ 0) hm).mp ht
  filter_upwards [hs] with e he
  rw [ae_restrict_iff' h.borel,ae_iff] at he
  apply measure_mono_null _ he
  intro x hx f
  exact hx.2 ⟨hx.1,f hx.1⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem same_chord (z : Screen e) (hs : T ⊆ J) (hh : chord (J \ T) e z = ∅) :
    chord T e z = chord J e z := by
  ext t
  exact ⟨fun ht => hs ht,fun ht => Classical.byContradiction fun h0 =>
    (eq_empty_iff_forall_notMem.mp hh t) ⟨ht,h0⟩⟩

def sameLines (J T : Set E) (e : E) : Prop :=
  ∀ᵐ z : Screen e ∂volume, chord T e z = chord J e z

theorem same_lines (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) (hs : T ⊆ J)
    (h0 : surface k E (J \ T) = 0) : sameLines J T e := by
  have h1 := null_slices hd he h0
  exact h1.mono fun z hz => same_chord z hs hz

theorem Covered.visible_slices (h : Covered k J) (hd : finrank ℝ E = k+1) (hk : 0 < k)
    (hb : Measurable b) (hn : ∀ x ∈ J, b x ≠ 0) :
    ∀ᵐ e ∂directionMeasure k E, sameLines J (visible J b e.val) e.val := by
  refine (h.detect hd hk hb hn).mono fun v hv => ?_
  exact same_lines hd (mem_sphere_zero_iff_norm.mp v.property) (fun _ hx => hx.1) hv

#print axioms Covered.detect
#print axioms same_chord
#print axioms same_lines
#print axioms Covered.visible_slices

end NonLocalLib.Kernel.Slicing
