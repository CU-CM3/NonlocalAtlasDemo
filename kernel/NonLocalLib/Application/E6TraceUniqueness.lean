module

public import NonLocalLib.Application.E5TraceEvolution

/-!
# E6 · Uniqueness from positive-strip comparison

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1,
Theorem 6.1, PDF p. 16. This revision uses the jump-energy
formulation, with finite-trace bounded energy tests and the stationary solver
constructed by minimization.
It avoids integrating the energy down to zero in the backward test.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6TraceUniqueness
open MeasureTheory NonLocalLib.Kernel OrderGap E5Tests E5TraceEvolution

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m t : ℝ} {u v : ℝ → X → ℝ}
    {G F : ℝ → Energy κ} {f : X → ℝ}

-- archived version: E6-t6-1@2
/-- Uniqueness for a prescribed L¹ datum, at every nonnegative time.
Individual slices at almost every positive time are integrable and bounded. -/
theorem uniqueness (hu : Solution μ κ m (Regular μ) u G) (hv : Solution μ κ m (Regular μ) v F)
    (hk : κ ≪ μ.prod μ) (hm : 0 < m)
    (hf : Integrable f μ) (hu₀ : u 0 =ᵐ[μ] f) (hv₀ : v 0 =ᵐ[μ] f)
    (ht : 0 ≤ t) : u t =ᵐ[μ] v t := by
  have he := hu₀.trans hv₀.symm
  rcases ht.eq_or_lt with h|h
  · exact h ▸ he
  have h₁ := hu.finite 0 le_rfl
  have h₂ := hv.finite 0 le_rfl
  have h₃ := hu.finite t h.le
  have h₄ := hv.finite t h.le
  have h₀ : gap μ f f = 0 := (ordered hf hf).mpr (Filter.Eventually.of_forall fun _ => le_rfl)
  apply OrderGap.unique h₃ h₄ hf
  · rw [h₀,← (ordered h₁ h₂).mpr he.le]
    exact contraction hu hv hk hm le_rfl h
  · rw [h₀,← (ordered h₂ h₁).mpr he.symm.le]
    exact contraction hv hu hk hm le_rfl h

#print axioms uniqueness

end NonLocalLib.Application.E6TraceUniqueness
