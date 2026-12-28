module

public import NonLocalLib.Application.H7FifthPaths
public import NonLocalLib.Application.H7FifthSampled

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Constructing the positive spectral measure on the whole truncated sector
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
variable {L M J : ℂ → E} {μ : Measure ℝ}

-- claim: H7-t4-1@1
/-- The full fractional symbol and the sampled symbol have one common positive
measure on the strip. No moment formula or contour formula is assumed. -/
theorem canonical_spectral (A : Narrow K d θ) (s : Sector τ t⁻¹ R θ)
    (ha : 0 < α) (ha' : α < 1) : spectral (spectrum α τ) τ t R θ α := by
  intro r φ hp
  have hm : (τ:ℂ)*point r φ ∈ Complex.slitPlane := by
    apply sector_slit A
    exact ⟨τ*r,φ,mul_pos s.step (s.radius.trans_le hp.radius),hp.angle,point_scale _ _ _⟩
  obtain ⟨_,h⟩ := A.strip s hp
  exact ⟨spectrum_support _ _,memory_integrable ha ha' s.step hm,
    sampled_integrable ha ha' s.step h A.slope.le A.small,
    memory_exact ha ha' s.step hm,rfl⟩

#print axioms canonical_spectral

end NonLocalLib.Application.H7.Fifth
