module

public import NonLocalLib.Application.G8MinimumDensityCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characterization of the zero-trace space of the singular weight
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

variable [Fintype ι] [μ.IsAddHaarMeasure] [Nontrivial E]

-- claim: G8-t2-4@1
/-- Theorem 2.4 on p. 10. The closure on p. 7 uses smooth tests
on the *closed* domain with support separated from each label.
Each C¹ approximant is first multiplied by a distant plateau and
mollified in both value and first derivative. The cost of each
shrinking cutoff is bounded by the energy on that same ball. -/
theorem trace_characterization (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : LabelData μ Ω γ p a b s)
    (hg : AEStronglyMeasurable γ (μ.restrict Ω))
    (hc : ContinuousOn γ (closure Ω \ range p)) (H : Weighted μ Ω γ u G) :
    labelClosure μ Ω γ p u G ↔ ∀ i, trace μ u (p i) = 0 := by
  have hs : 0 < 4*s := mul_pos (by norm_num) h.radius
  have hl : ∀ᵐ x ∂μ.restrict Ω, ∀ i, dist x (p i) ≤ 4*s/4 → (b/dist x (p i))^a ≤ γ x := by
    filter_upwards [h.formula] with x hx
    intro i hi
    rw [hx i (by linarith)]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨R,hR,hz⟩ := interior_labels ho h.interior hs h.length h.exponent hl
  exact ⟨fun h₁ i => closure_trace ho hb (hz i) h.critical H h₁ i rfl,
    trace_closure ho hb h H hg hc (smooth_core ho hb H.toH1) hz hR⟩

#print axioms trace_characterization

end NonLocalLib.Application.G8.Balls.Variational
