module

public import NonLocalLib.Application.A7UniformDecay
public import NonLocalLib.Application.A7FifthFractional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Theorem 1 with a sharp coefficient test, pp. 272–273

Use the continuous inverse transform at every time. The comparison
heat flow is evaluated with precisely the same initial data.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

-- claim: A7-t1@2
/-- A uniform expansion, its exact residual for every proposed real
coefficient, and the sharp leading constant in the decay of the height.
The L¹-norm coefficient works exactly on the nonnegative cone. -/
theorem coefficient_test [Nontrivial X] (h : Law J) (ha : 0 < a) (hA : 0 < A)
    (g : angularExpansion J a A) {u : State X} (hu : Integrable (angular (⇑u)))
    {w : ℝ → State X} (hw : Mild (rate h.integrable) u w) :
    let U := density (loss J) (wave u)
    (∀ t, 0 ≤ t → Continuous (U t) ∧ U t =ᵐ[volume] complexify (⇑(w t))) ∧
    (∃ v, solution u a A v ∧
      Tendsto (fun t => t ^ ((finrank ℝ X:ℝ)/a) * (⨆ x, ‖U t x - v t x‖)) atTop (𝓝 0)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → height J u t ≤ C / t ^ ((finrank ℝ X:ℝ)/a)) ∧
    Asymptotic J a A u (∫ x, u x) ∧
    (Asymptotic J a A u ‖u‖ ↔ ∀ᵐ x ∂volume, 0 ≤ u x) ∧
    (∀ k : ℝ, Tendsto (fun t => ⨆ x : X, ‖rescaled J a u t x - (k:ℂ) * attractor a A x‖)
      atTop (𝓝 (|(∫ x, u x)-k| * ‖attractor a A (0:X)‖))) ∧
    Tendsto (fun t => t ^ ((finrank ℝ X:ℝ)/a) * height J u t) atTop
      (𝓝 (|∫ x, u x| * ‖attractor a A (0:X)‖)) := by
  have hi := integrable_cycles hu
  have hp := (signed_profile h ha hA g hu).2.1
  have hc : 0 < coefficientInCycles a A := by unfold coefficientInCycles; positivity
  refine ⟨?_,⟨_,heat_solution a hA hi,scaled_error h ha hc g.cycles hi⟩,
    uniform_decay ha h hi hp,hp,norm_criterion h ha hA g hu,profile_distance hp,
    height_limit h hi hp⟩
  intro t ht
  rw [hw.unique (show t ∈ Ici 0 from ht)]
  exact ⟨L1Inversion.inverse_continuous
    (profile_integrable h.continuous.measurable h.loss_nonneg hi ht),jump_ae h ht hi⟩

#print axioms coefficient_test

end NonLocalLib.Application.A7.Fifth
