module

public import NonLocalLib.Application.H3FifthInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a probability-one statement to valid paths

Countably many strict inequalities suffice. On a measurable null
superset of the exceptions we can use a single valid path. Equality of
the inverse observations is needed only almost surely.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Dependence
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {U : Ω → ℝ → ℝ}

omit [IsProbabilityMeasure P] in
theorem valid_paths
    (hp : ∀ᵐ ω ∂P, U ω 0 = 0 ∧ MonotoneOn (U ω) (Ici 0) ∧
      (∀ t ≥ 0, ContinuousWithinAt (U ω) (Ici t) t) ∧
      (∀ a, ∃ t > 0, a < U ω t))
    (hinc : ∀ s t : ℝ, 0 ≤ s → s < t → ∀ᵐ ω ∂P, U ω s < U ω t) :
    ∀ᵐ ω ∂P, Path (U ω) := by
  have hq : ∀ᵐ ω ∂P, ∀ a b : ℚ, 0 ≤ (a:ℝ) → (a:ℝ) < b → U ω a < U ω b := by
    simp only [ae_all_iff]
    intro a b h₁ h₂
    exact hinc _ _ h₁ h₂
  filter_upwards [hp,hq] with ω hω h
  refine ⟨hω.1, ?_, hω.2.2.1, hω.2.2.2⟩
  intro s hs t ht hst
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hst
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
  have h₁ : 0 ≤ (a:ℝ) := le_trans hs ha.le
  have h₂ : 0 ≤ (b:ℝ) := h₁.trans hb.le
  exact lt_of_le_of_lt (hω.2.1 hs h₁ ha.le) ((h a b h₁ hb).trans_le (hω.2.1 h₂ ht hb'.le))

theorem modification (hp : ∀ᵐ ω ∂P, Path (U ω))
    (hm : ∀ t ≥ 0, Measurable (fun ω => U ω t)) :
    ∃ V : Ω → ℝ → ℝ, (∀ ω, Path (V ω)) ∧
      (∀ t ≥ 0, Measurable (fun ω => V ω t)) ∧ U =ᵐ[P] V := by
  classical
  obtain ⟨a,ha⟩ := hp.exists
  obtain ⟨s,hs,hms,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let V : Ω → ℝ → ℝ := s.piecewise (fun _ => U a) U
  refine ⟨V,?_,?_,?_⟩
  · intro ω
    by_cases h : ω ∈ s
    · simpa [V,h] using ha
    · have hw : Path (U ω) := Classical.byContradiction fun he => h (hs he)
      simpa [V,h] using hw
  · intro t ht
    have eq : (fun ω => V ω t) = s.piecewise (fun _ => U a t) (fun ω => U ω t) := by
      funext ω
      by_cases h : ω ∈ s <;> simp [V,h]
    rw [eq]
    exact Measurable.piecewise hms measurable_const (hm t ht)
  · have hne : ∀ᵐ ω ∂P, ω ∉ s := by simpa [ae_iff] using hz
    filter_upwards [hne] with ω h
    simp [V,h]

#print axioms valid_paths
#print axioms modification

end NonLocalLib.Application.H3.Dependence
