module

public import NonLocalLib.Kernel.Resolvent
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N18 · Operator-valued fractional-power representation

Bonito and Pasciak, arXiv:1307.0888v2, Theorem 2.1 and (11), pp. 5–7.
https://arxiv.org/pdf/1307.0888v2
PDF SHA-256 0bde60a1746144c1c4d978666bf713c509a4011219a0ecdf5cd6f14a98d79b0f.

We use the spectral convention on p. 5. The eigenvalues μ below belong to
the solution operator T, so the first scalar response is μ/(μ+t²). Its
companion is μ/(1+t²μ). The integral equalities are in the space of bounded
operators on a complete real normed space.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N18

open Set MeasureTheory NonLocalLib.Kernel.Resolvent

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spectral input from the variational resolvents and (10). Completeness
of the modes is expressed by density of their linear span. -/
structure Diagonal (v : ι → E) (μ : ι → ℝ) (β : ℝ)
    (R₁ R₂ : ℝ → E →L[ℝ] E) (Tβ : E →L[ℝ] E) : Prop where
  total : Dense (Submodule.span ℝ (Set.range v) : Set E)
  positive : ∀ i, 0 < μ i
  first : ∀ i t, 0 < t → R₁ t (v i) = scalar (μ i) t • v i
  second : ∀ i t, 0 < t → R₂ t (v i) = (μ i / (1 + t ^ 2 * μ i)) • v i
  power : ∀ i, Tβ (v i) = (μ i ^ β) • v i

variable {v : ι → E} {μ : ι → ℝ} {β C : ℝ}
    {R₁ R₂ : ℝ → E →L[ℝ] E} {Tβ : E →L[ℝ] E}

theorem Diagonal.inversion (h : Diagonal v μ β R₁ R₂ Tβ) (t : ℝ) (ht : 0 < t) :
    R₁ t⁻¹ = t ^ 2 • R₂ t := by
  apply ContinuousLinearMap.ext_on h.total
  rintro _ ⟨i, rfl⟩
  change R₁ t⁻¹ (v i) = t ^ 2 • R₂ t (v i)
  rw [h.first i _ (inv_pos.mpr ht), h.second i t ht, ← mul_smul, scalar]
  congr 1
  have hμ := h.positive i
  field_simp
  ring

variable [CompleteSpace E]

/-- Evaluate the Bochner integral on each mode and use density to identify
the whole operator. The scalar scaling identity is proved by substitution. -/
theorem Diagonal.evaluate (h : Diagonal v μ β R₁ R₂ Tβ)
    (hi : IntegrableOn (weighted β R₁) (Ioi 0)) :
    (∫ t in Ioi 0, weighted β R₁ t) = constant β • Tβ := by
  apply ContinuousLinearMap.ext_on h.total
  rintro _ ⟨i, rfl⟩
  change (∫ t in Ioi 0, weighted β R₁ t) (v i) = constant β • Tβ (v i)
  rw [ContinuousLinearMap.integral_apply hi, h.power, ← mul_smul, mul_comm,
    ← scalar_integral β (h.positive i), ← integral_smul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change t ^ (2 * β - 1) • R₁ t (v i) =
    (t ^ (2 * β - 1) * scalar (μ i) t) • v i
  rw [h.first i t ht, mul_smul]

-- claim: N18-t2-1@1
/-- The spectral form of Theorem 2.1 for 0 < β < 1. Under the supplied
positive total eigenfamily, the three specified eigenvalue actions, strong
measurability and the two endpoint norm bounds, both Bochner formulas
equal the spectral fractional inverse in operator norm. We prove integrability,
positivity of the normalizing integral, the square-root substitution and
the split at t = 1. Deriving the spectral inputs from the underlying elliptic
variational problem and evaluating Cβ by a trigonometric formula remain
outside this statement. -/
theorem fractionalInverse (hβ : β ∈ Ioo (0 : ℝ) 1) (h : Diagonal v μ β R₁ R₂ Tβ)
    (hm₁ : StronglyMeasurable R₁) (hm₂ : StronglyMeasurable R₂)
    (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖R₁ t‖ ≤ C)
    (htail : ∀ t > 1, ‖R₁ t‖ ≤ C / t ^ 2)
    (h2 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖R₂ t‖ ≤ C) :
    0 < constant β ∧
    IntegrableOn (weighted β R₁) (Ioi 0) ∧
    IntegrableOn (weighted (1 - β) R₂) (Ioc 0 1) ∧
    (constant β)⁻¹ • (∫ t in Ioi 0, weighted β R₁ t) = Tβ ∧
    (constant β)⁻¹ • ((∫ t in Ioc 0 1, weighted β R₁ t) +
      ∫ t in Ioc 0 1, weighted (1 - β) R₂ t) = Tβ := by
  have hi := NonLocalLib.Kernel.Resolvent.integrable hβ hm₁ h0 htail
  have hc := constant_pos hβ
  refine ⟨hc, hi, integrable_unit (sub_pos.mpr hβ.2) hm₂ h2, ?_, ?_⟩
  · rw [h.evaluate hi, inv_smul_smul₀ hc.ne']
  · rw [← NonLocalLib.Kernel.Resolvent.split hi h.inversion, h.evaluate hi, inv_smul_smul₀ hc.ne']

#print axioms Diagonal.evaluate
#print axioms fractionalInverse

end NonLocalLib.Application.N18
