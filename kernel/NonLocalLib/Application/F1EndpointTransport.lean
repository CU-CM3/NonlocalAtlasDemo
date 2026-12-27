module

public import NonLocalLib.Application.F1EndpointMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrate the midpoint bound in both orientations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module
namespace Region
variable (D : Region E)

theorem travel {g : E × E → ℝ} (hg : Integrable g D.pairs) (hn : ∀ x, 0 ≤ g x) :
    Integrable (g ∘ first) D.pairs ∧
    (∫ x, g (first x) ∂D.pairs) ≤ (2:ℝ)^(finrank ℝ E)*(∫ x, g x ∂D.pairs) := by
  have p := hg.smul_measure (ENNReal.ofReal_ne_top (r := (2:ℝ)^finrank ℝ E))
  have q := p.mono_measure D.first_bound
  refine ⟨q.comp_measurable first_m,?_⟩
  have u := integral_mono_measure D.first_bound (Eventually.of_forall hn) p
  rw [integral_map first_m.aemeasurable q.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at u
  exact u

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem flip {g : E × E → ℝ} (hg : Integrable g D.pairs) :
    Integrable (g ∘ Prod.swap) D.pairs ∧
    (∫ x, (g ∘ Prod.swap) x ∂D.pairs) = ∫ x, g x ∂D.pairs :=
  ⟨(Measure.measurePreserving_swap (μ := D.μ) (ν := D.μ)).integrable_comp_of_integrable hg,
    integral_prod_swap g⟩

theorem contraction {g q : E × E → ℝ} (hg : Integrable g D.pairs)
    (hq : Integrable q D.pairs) (hn : ∀ x, 0 ≤ g x) (hc : 0 ≤ c)
    (e : ∀ x, q x ≤ c*(g (first x)+g (first x.swap))) :
    (∫ x, q x ∂D.pairs) ≤ c*(2*(2:ℝ)^finrank ℝ E)*(∫ x, g x ∂D.pairs) := by
  obtain ⟨p,r⟩ := D.travel hg hn
  obtain ⟨u,v⟩ := D.flip p
  apply (integral_mono hq ((p.add u).const_mul c) e).trans
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add p u,v]
  simp only [Function.comp_apply]
  linarith [mul_le_mul_of_nonneg_left r hc]

end Region

end NonLocalLib.Application.F1.Endpoint
