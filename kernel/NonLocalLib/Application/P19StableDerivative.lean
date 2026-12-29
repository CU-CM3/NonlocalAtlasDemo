module

public import NonLocalLib.Application.P18P19Derivative
import Mathlib.Tactic.Ring

/-! # The normalized force pairing for vector bonds -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Derivative
open Set Filter Topology MeasureTheory NonLocalLib.Application.P18P19.Derivative
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {F V W : ℕ → Lp ℝ 2 ν} {v w : Lp ℝ 2 ν} {s : ℕ → X → ℝ}
    {B C M : ℝ} {p : ℝ → ℝ}

-- claim: P19-t6-7@2
/-- In the stable zone of (5.12), compute the normalized pairing
corresponding to (6.61) before identifying it with a stress tensor.
The numerical coefficient produced by the derivative is retained.
The weak and strong limits and uniform bounds remain inputs. -/
theorem stablePair (ω : ℝ)
    (hc : ContinuousWithinAt p (Ici 0) 0) (ha : ∀ r ≥ 0, |p r| ≤ M)
    (hb : 0 ≤ B) (norms : ∀ n, ‖V n‖^2 + ‖F n‖^2 ≤ C)
    (scale : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᵐ x ∂ν, s n x ∈ Icc 0 δ)
    (test : ∀ n, ∀ᵐ x ∂ν, |W n x| ≤ B)
    (law : ∀ n, ∀ᵐ x ∂ν, F n x = 2*V n x*p (s n x*(V n x)^2))
    (weak : ∀ q, Tendsto (fun n => ⟪V n,q⟫) atTop (𝓝 ⟪v,q⟫))
    (strong : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => ⟪F n,W n⟫/ω) atTop (𝓝 (2 * (p 0 * ⟪v,w⟫/ω))) := by
  have h := derivativeLimit (D := fun _ => ∅) hc ha hb (fun _ => MeasurableSet.empty)
    (by simp)
    norms scale test (by simpa using law) weak strong
  rw [show 2*(p 0*⟪v,w⟫/ω) = (2*p 0*⟪v,w⟫)/ω by ring]
  exact h.div_const _

#print axioms stablePair
end NonLocalLib.Application.P19.Derivative
