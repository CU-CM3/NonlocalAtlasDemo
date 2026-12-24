module

public import NonLocalLib.Application.N10Planar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N10 · A sharp face-energy threshold in every dimension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N10.Planar
open Set MeasureTheory Filter

-- claim: N10-result-2@2
/-- Section 5.2. The weight for a d-dimensional fractional kernel
includes the radial Jacobian. The angular law records the normal cosine
on a hemisphere. The result is per unit area for one flat interface,
including the positive lower cutoff and the endpoint s = 1/2. -/
theorem interface {σ : Measure ℝ} [IsFiniteMeasure σ] (a : Angles σ)
    {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    (∀ d : ℕ, ∀ r : ℝ, 0 < r →
      r^((d:ℝ)-1) * r^(-(d:ℝ)-2*s) = fractional s r) ∧
    (∀ k : ℝ → ℝ, Measurable k → IntegrableOn k (Ioo 0 δ) →
      Integrable (bond k) (beam σ 0 δ)) ∧
    (Integrable (bond (fractional s)) (beam σ 0 δ) ↔ s < 1/2) ∧
    (s < 1/2 → (∫ p, bond (fractional s) p ∂beam σ 0 δ) =
      area σ * (δ^(1-2*s)/(1-2*s))) ∧
    (∀ ε > 0, Integrable (bond (fractional s)) (beam σ ε δ)) := by
  obtain ⟨k,b,e,t⟩ := jumpThreshold hδ s
  have m : Measurable (fractional s) := measurable_id.pow_const _
  refine ⟨?_,fun f hf hi => (criterion a hf le_rfl).mpr (k f hf hi),
    (criterion a m le_rfl).trans b,?_,fun ε h => (criterion a m h.le).mpr (t ε h)⟩
  · intro d r hr
    rw [← Real.rpow_add hr,show (d:ℝ)-1+(-(d:ℝ)-2*s)=-1-2*s by ring]
    rfl
  · intro hs
    rw [formula a m (b.mpr hs),e hs]

#print axioms interface
end NonLocalLib.Application.N10.Planar
