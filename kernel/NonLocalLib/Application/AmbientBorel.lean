module
public import NonLocalLib.Application.AmbientUnique
public import NonLocalLib.Kernel.BoundedPass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borel values of the measures representing interior distributions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.BoundedTest
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  {U : Set X} {L K J : (X → ℝ) → ℝ} {σ τ ρ : SignedMeasure X}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
theorem finite_window (μ : Measure X) (h : μ Uᶜ = 0)
    {A : Set X} (hA : MeasurableSet A) :
    (∫ x, window U A x ∂μ) = μ.real A := by
  have hu : ∀ᵐ x ∂μ, x ∈ U := ae_iff.mpr h
  refine (integral_congr_ae (hu.mono fun x hx => window_eq U A hx)).trans ?_
  exact integral_indicator_one hA

/-- Bounded-test extension with the actual Borel values of the
represented measure. No sign convention is hidden in this extension. -/
theorem Represents.borel (h : Represents U L σ) :
    ∃ R, Passes U R ∧ (∀ φ, TestOn U φ → R φ = L φ) ∧
      (∀ A, MeasurableSet A → R (window U A) = σ A) := by
  obtain ⟨_,m,rfl,hm⟩ := h
  let := m.pos_finite
  let := m.neg_finite
  have hi := m.inside
  rw [_root_.add_apply,add_eq_zero] at hi
  refine ⟨_,(finite_pass U m.pos).sub (finite_pass U m.neg),
    fun φ hh => (hm φ hh).symm,fun A hA => ?_⟩
  rw [finite_window _ hi.1 hA,finite_window _ hi.2 hA,m.value hA]

variable [FiniteDimensional ℝ X]

theorem Represents.linear (ho : IsOpen U) (h : Represents U L σ)
    (g : Represents U K τ) (r : Represents U J ρ) (a b : ℝ)
    (he : ∀ φ, TestOn U φ → L φ = a * K φ + b * J φ)
    {A : Set X} (hA : MeasurableSet A) :
    σ A = a * τ A + b * ρ A := by
  obtain ⟨R,hR,hr,hσ⟩ := h.borel
  obtain ⟨S,hS,hs,hτ⟩ := g.borel
  obtain ⟨T,hT,ht,hρ⟩ := r.borel
  rw [← hσ A hA,← hτ A hA,← hρ A hA]
  apply hR.ext ((hS.scale a).add (hT.scale b)) _ (mask_borel ho hA)
  intro φ hd hc hu _
  have hp : TestOn U φ := ⟨hd,hc,hu⟩
  rw [hr φ hp,hs φ hp,ht φ hp,he φ hp]

#print axioms finite_window
#print axioms Represents.borel
#print axioms Represents.linear

end NonLocalLib.Application.BoundedTest
