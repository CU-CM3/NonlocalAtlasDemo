module

public import NonLocalLib.Kernel.GraphMatching
import Mathlib.Tactic.Positivity

/-!
# M1 closed events and weak convergence

Every relative closed event for the strong M1 graph comparison is
measurable on coordinate-measurable cadlag paths. Restricting to
those paths also transfers the J1 probability upper bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {p q r v u : ℝ}

variable {Ω W ι : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {l : Filter ι} {X : ι → Ω → ℝ → E} {A : W → ℝ → E} {C : Set (ℝ → E)}

theorem measurable_graph [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hp : ∀ w, IsCadlag (A w)) (he : ∀ t, Measurable (fun w => A w t))
    (hc : ClosedM C) : MeasurableSet (A ⁻¹' C) := by
  have hh : A ⁻¹' C = A ⁻¹' (C ∩ {y | IsCadlag y}) :=
    Set.ext fun w => ⟨fun h => ⟨h,hp w⟩,fun h => h.1⟩
  rw [hh]
  exact measurable_closed hp he (closed_restriction hc)

theorem strong_limit (hx : ∀ᶠ i in l, ∀ ω, IsCadlag (X i ω))
    (h : Weak ClosedJ P X l Q A) : Weak ClosedM P X l Q A := by
  intro C hc ε he
  filter_upwards [hx,h _ (closed_restriction hc) ε he] with i hi hv
  have hm : X i ⁻¹' C ⊆ X i ⁻¹' (C ∩ {y | IsCadlag y}) := fun w hw => ⟨hw,hi w⟩
  exact (measureReal_mono hm).trans (hv.trans
    (add_le_add (measureReal_mono (preimage_mono inter_subset_left)) le_rfl))

#print axioms strong_limit
#print axioms measurable_graph

end NonLocalLib.Kernel.Skorokhod
