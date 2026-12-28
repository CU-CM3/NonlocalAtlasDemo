module

public import NonLocalLib.Application.A7FifthLogTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The logarithmic heat clock for positive coefficient

The proof of the positive branch retains the same initial datum.
The zero coefficient is outside this branch.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

theorem heat_clock (c : ℝ) (u : State X) (t : ℝ) :
    density (heat 2 (logHeat c)) (wave u) (t * log t) =
      density (heat 2 (logHeat c * log t)) (wave u) t := by
  have he : profile (heat 2 (logHeat c)) (wave u) (t * log t) =
      profile (heat 2 (logHeat c * log t)) (wave u) t := by
    funext ξ
    rw [profile,profile,heat,heat]
    have hh : logHeat c * ‖ξ‖ ^ (2:ℝ) * (t * log t) =
        logHeat c * log t * ‖ξ‖ ^ (2:ℝ) * t := by ring
    rw [hh]
  rw [density,density,he]

-- claim: A7-t5-1@1
/-- Theorem 5.1, p. 290, positive-coefficient case. Start from the
angular expansion and the real L¹ solution, derive uniform low-
and high-frequency bounds and prove the physical supremum limit
with the heat clock t log t. Positivity of c is explicit here. -/
theorem logarithmic_heat [Nontrivial X] (h : Law J) {c : ℝ} (hc : 0 < c)
    (g : logExpansion J c) {u : State X} (hu : Integrable (angular (⇑u))) :
    ∃ U V : ℝ → X → ℂ,
      (∀ t, 0 ≤ t → Continuous (U t) ∧ U t =ᵐ[volume]
        complexify (⇑(evolve (rate h.integrable) u t))) ∧ solution u 2 (c/2) V ∧
      Tendsto (fun t => (t * log t) ^ ((finrank ℝ X:ℝ)/2) *
        (⨆ x, ‖U t x - V (t * log t) x‖)) atTop (𝓝 0) := by
  have hi := integrable_cycles hu
  refine ⟨density (loss J) (wave u),density (heat 2 (logHeat c)) (wave u),?_,
    heat_solution 2 (half_pos hc) hi,?_⟩
  · intro t ht
    exact ⟨L1Inversion.inverse_continuous
      (profile_integrable h.continuous.measurable h.loss_nonneg hi ht),jump_ae h ht hi⟩
  simp_rw [heat_clock]
  exact log_decay h hc g hi

#print axioms logarithmic_heat

end NonLocalLib.Application.A7.Fifth
