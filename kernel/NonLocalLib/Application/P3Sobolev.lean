module

public import NonLocalLib.Application.P3
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P3Sobolev

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Squared spectral density with j=1 for the energy, j=2 for the
stronger graph norm. u is the squared modulus of a Fourier component. -/
def density (j : ℕ) (m u : X → ℝ) (ξ : X) := (1 + m ξ)^j * u ξ

theorem embed {m q u : X → ℝ} {K : ℝ} {j : ℕ}
    (hm : ∀ ξ, 0 ≤ m ξ) (hu : ∀ ξ, 0 ≤ u ξ)
    (hc : ∀ ξ, 1 + m ξ ≤ K*(1+q ξ))
    (he : AEStronglyMeasurable (density j m u) μ) (hi : Integrable (density j q u) μ) :
    Integrable (density j m u) μ ∧ (∫ ξ, density j m u ξ ∂μ) ≤
      K^j * ∫ ξ, density j q u ξ ∂μ := by
  have hle (ξ : X) : density j m u ξ ≤ K^j * density j q u ξ := by
    unfold density
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg zero_le_one (hm ξ)) (hc ξ) j) (hu ξ)
  have ha : Integrable (density j m u) μ := by
    apply (hi.const_mul (K^j)).mono' he
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ density j m u ξ from
      mul_nonneg (pow_nonneg (add_nonneg zero_le_one (hm ξ)) j) (hu ξ))]
    exact hle ξ
  refine ⟨ha, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono ha (hi.const_mul _) hle

-- claim: P3-t2-14@1
/-- Theorem 2.14. Use a frequency and polarization index ξ and
the corresponding symbol eigenvalue m. Upper growth of order 2α
and lower growth above unit frequency imply equivalence of both
inhomogeneous Fourier domains (take j=1 and j=2) and two-sided
squared-norm bounds. The radial estimates of Lemmas 2.12–2.13
and spectral representation of the operator are inputs. -/
theorem equivalence {m r u : X → ℝ} {c C α : ℝ} (j : ℕ)
    (hr : ∀ ξ, 0 ≤ r ξ) (hm : ∀ ξ, 0 ≤ m ξ) (hu : ∀ ξ, 0 ≤ u ξ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hlo : ∀ ξ, 1 ≤ r ξ ^ (2*α) → c * r ξ ^ (2*α) ≤ m ξ)
    (hhi : ∀ ξ, m ξ ≤ C * r ξ ^ (2*α))
    (he : AEStronglyMeasurable (density j m u) μ)
    (hf : AEStronglyMeasurable (density j (fun ξ => r ξ ^ (2*α)) u) μ) :
    let q := fun ξ => r ξ ^ (2*α)
    (Integrable (density j m u) μ ↔ Integrable (density j q u) μ) ∧
      (Integrable (density j m u) μ →
        (∫ ξ, density j q u ξ ∂μ) ≤ (2+c⁻¹)^j * (∫ ξ, density j m u ξ ∂μ) ∧
        (∫ ξ, density j m u ξ ∂μ) ≤ (1+C)^j * ∫ ξ, density j q u ξ ∂μ) := by
  intro q
  have hp (ξ : X) : 0 ≤ q ξ := Real.rpow_nonneg (hr ξ) _
  have upper (ξ : X) : 1 + m ξ ≤ (1+C)*(1+q ξ) := by
    have h : m ξ ≤ C * q ξ := hhi ξ
    linarith only [h, hC, hp ξ]
  have lower (ξ : X) : 1 + q ξ ≤ (2+c⁻¹)*(1+m ξ) := by
    have hg := inv_nonneg.mpr hc.le
    have hv := mul_nonneg hg (hm ξ)
    rcases le_total (q ξ) 1 with h | h
    · linarith only [h, hm ξ, hg, hv]
    · have h' : q ξ ≤ c⁻¹ * m ξ := (le_inv_mul_iff₀ hc).mpr (hlo ξ h)
      linarith only [h', hm ξ, hg]
  have h₁ := embed hp hu lower hf
  have h₂ := embed hm hu upper he
  exact ⟨⟨fun h => (h₁ h).1, fun h => (h₂ h).1⟩, fun h => ⟨(h₁ h).2, (h₂ (h₁ h).1).2⟩⟩
#print axioms equivalence

end NonLocalLib.Application.P3Sobolev
