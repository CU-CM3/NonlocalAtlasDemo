module

public import NonLocalLib.Application.A7FifthCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Variational constant on the zero-average space

Use the quotient in (27) even when it vanishes. The half-energy is
computed on the product measure. No spectral or compactness result
is needed for this estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

open Jump.Square
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

open Interaction.Scalar

def beta (μ : Measure X) (k : X → X → ℝ) :=
  sInf {s | ∃ u : Lp ℝ 2 μ, zeroAverage u ∧ u ≠ 0 ∧
    s = dirichlet μ k (⇑u) (⇑u) / ‖u‖ ^ 2}

theorem beta_eq (a : Jump.Rate X) (hs : ∀ x y, a.k x y = a.k y x)
    (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hB : ∀ u, ∀ᵐ x ∂μ, B u x = ∫ y, Jump.transfer a a (⇑u) x y ∂μ) :
    RayleighFlow.bottom B zeroAverage = beta μ a.k := by
  unfold RayleighFlow.bottom RayleighFlow.ratios beta
  simp only [negative_form a hs _ _ (hB _)]

theorem square_decay (a : Jump.Rate X) (hs : ∀ x y, a.k x y = a.k y x)
    (hm : μ.real univ ≠ 0) (u : Lp ℝ 2 μ) :
    ∃ v : ℝ → Lp ℝ 2 μ, (∀ t, 0 ≤ t → forget μ (v t) =
      evolve (Jump.generator a a μ) (forget μ u) t) ∧
      ∀ t, 0 ≤ t → ‖v t - center u‖ ≤ Real.exp (-beta μ a.k * t) * ‖u - center u‖ := by
  obtain ⟨B,hB,he⟩ := square_action a a μ
  refine ⟨evolve B u,he u,fun t ht => ?_⟩
  rw [← beta_eq a hs B hB]
  apply RayleighFlow.subtract B zeroAverage u (center u) (constant_equilibrium a B hB u) _ ht
  exact fun s h => centered hm u _ (total a hs u _ h (he u s h))

#print axioms square_decay

end NonLocalLib.Application.A7.Fifth
