module

public import NonLocalLib.Application.A7FifthHeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Fractional heat comparison, Theorem 2.2

Chasseigne, Chaves and Rossi (2006), pp. 279–280. As specified
in the proof on p. 279, the heat equation is interpreted by its
Fourier formula. Inversion takes a continuous version of each field.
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

open FourierTransform NonLocalLib.Kernel.L1Inversion
open scoped SchwartzMap

def solution (f : State X) (a A : ℝ) (v : ℝ → X → ℂ) : Prop :=
  v 0 =ᵐ[volume] complexify (⇑f) ∧
    ∀ t, 0 ≤ t → Continuous (v t) ∧ (∀ x, conj (v t x) = v t x) ∧
      ∃ F : X → ℂ, Integrable F ∧ v t = 𝓕⁻ F ∧
        (∀ φ : 𝓢(X,ℂ), (∫ x, 𝓕 φ x • v t x) = ∫ ξ, φ ξ • F ξ) ∧
        ∀ η, F ((2*π)⁻¹ • η) = (exp (-(A * ‖η‖ ^ a * t)) : ℂ) * angular (⇑f) η

theorem heat_solution (a : ℝ) (hA : 0 < A) {f : State X} (hf : Integrable (wave f)) :
    solution f a A (density (heat a (coefficientInCycles a A)) (wave f)) := by
  refine ⟨initial_heat _ _ hf,fun t ht => ?_⟩
  have hi := profile_integrable
    (show Measurable (heat (X:=X) a (coefficientInCycles a A)) by unfold heat; fun_prop)
    (fun _ => by unfold heat coefficientInCycles; positivity) hf ht
  exact ⟨inverse_continuous hi,real_heat _ _ _ _,_,hi,rfl,transformed_heat hi,
    heat_angular f a A t⟩

-- claim: A7-t2-2@1
/-- Theorem 2.2, p. 279. Use the quotient form of the expansion at
zero, with A in angular frequency. For every real integral solution
of (1), the continuous representatives satisfy the scaled uniform
limit against the solution in the Fourier sense specified on p. 279.
Strict loss, both frequency bounds and Fourier inversion are derived. -/
theorem fractional_limit [Nontrivial X] (h : Law J) (ha : 0 < a) (hA : 0 < A)
    (g : angularExpansion J a A) {f : State X} (hf : Integrable (angular (⇑f)))
    {u : ℝ → State X} (hu : Mild (rate h.integrable) f u) :
    ∃ U V : ℝ → X → ℂ, (∀ t, 0 ≤ t → Continuous (U t) ∧
        U t =ᵐ[volume] complexify (⇑(u t))) ∧
      solution f a A V ∧
      Tendsto (fun t => t ^ ((finrank ℝ X:ℝ)/a) * (⨆ x, ‖U t x - V t x‖))
        atTop (𝓝 0) := by
  have hi := integrable_cycles hf
  have hc : 0 < coefficientInCycles a A := by unfold coefficientInCycles; positivity
  refine ⟨density (loss J) (wave f),_,?_,heat_solution a hA hi,
    scaled_error h ha hc g.cycles hi⟩
  intro t ht
  rw [hu.unique (show t ∈ Ici 0 from ht)]
  exact ⟨inverse_continuous (profile_integrable h.continuous.measurable h.loss_nonneg hi ht),
    jump_ae h ht hi⟩

#print axioms fractional_limit

end NonLocalLib.Application.A7.Fifth
