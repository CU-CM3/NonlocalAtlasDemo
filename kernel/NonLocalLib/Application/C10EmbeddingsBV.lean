module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10PotentialDistribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

open Derivative

variable {f : Space n → ℝ}

theorem equivalentIncrements (s : ℝ) {g : Space n → ℝ} (he : g =ᵐ[volume] f) :
    jump s g =ᵐ[pairVolume n] jump s f ∧ grad s g =ᵐ[volume] grad s f := by
  have h₀ := (Measure.quasiMeasurePreserving_fst (ν:=(volume : Measure (Space n)))).ae he
  have h₁ := (measurePreserving_add_prod volume volume).quasiMeasurePreserving.ae h₀
  constructor
  · filter_upwards [h₀,h₁] with p hx hy
    change g (p.1+p.2) = f (p.1+p.2) at hy
    rw [jump,jump,hx,hy]
  filter_upwards [he,Measure.ae_ae_of_ae_prod h₁] with x hx hy
  apply integral_congr_ae
  filter_upwards [hy] with z hz
  change g (x+z) = f (x+z) at hz
  simp only [NonLocalLib.Kernel.Translation.slope,hx,hz]

/-- Use an arbitrary L¹ representative. Verify the full weak gradient
identity first for a measurable representative, then transfer both
increments and gradients almost everywhere. -/
theorem jumpsDensity [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hj : Integrable (jump s f) (pairVolume n)) :
    represents s f volume (grad s f) ∧
    (∫ x, ‖grad s f x‖) ≤ normalization n s * seminorm s f ∧
    ∀ (φ : Space n → Space n) (L : ℝ≥0), LipschitzWith L φ → HasCompactSupport φ →
      (∫ x, f x * div s φ x) = -(∫ x, ⟪φ x,grad s f x⟫) := by
  let g := hf.1.mk f
  have he : g =ᵐ[volume] f := hf.1.ae_eq_mk.symm
  obtain ⟨h₁,h₂⟩ := equivalentIncrements s he
  obtain ⟨hi,hb,_,_,hp⟩ := variationOfJumps hs hs' g hf.1.stronglyMeasurable_mk
    (hf.congr he.symm) (hj.congr h₁.symm)
  have hd (φ : Space n → Space n) (L : ℝ≥0) (hl : LipschitzWith L φ) (hc : HasCompactSupport φ) :
      (∫ x, f x * div s φ x) = -(∫ x, ⟪φ x,grad s f x⟫) := by
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hl.continuous
    refine (integral_congr_ae (he.symm.mul (EventuallyEq.refl _ (div s φ)))).trans
      ((hp φ L B hl hB).trans (congrArg Neg.neg (integral_congr_ae ?_)))
    filter_upwards [h₂] with x hx
    rw [hx]
  refine ⟨⟨hi.congr h₂,?_⟩,?_,hd⟩
  · intro φ hm hc
    obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hm (by simp)
    exact hd φ L hl hc
  rw [← integral_congr_ae (h₂.mono fun x hx => congrArg norm hx),seminorm,← integral_congr_ae h₁]
  exact hb

#print axioms jumpsDensity

-- claim: C10-t3-18@1
/-- Theorem 3.18, p. 23, equations (3.23)–(3.26). The first part
identifies the fractional derivative measure and its mass, and tests
integration by parts against all compactly supported Lipschitz fields.
The second part starts with the ordinary BV derivative D, written in
polar form D = σ |D|. A dimensional bound gives the continuous map
to the jump space. The potential of D is locally integrable, absolutely
convergent almost everywhere, and yields the normalized gradient. -/
theorem embeddingsBV [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    (∀ f : Space n → ℝ, Integrable f → Integrable (jump s f) (pairVolume n) →
      Integrable (grad s f) ∧ BddAbove (tests s f) ∧
      Polar s f (volume.withDensityᵥ (grad s f)) ∧
      (∀ D, Polar s f D → D = volume.withDensityᵥ (grad s f) ∧
        D.variation.real univ ≤ normalization n s * seminorm s f) ∧
      ∀ (φ : Space n → Space n) (L : ℝ≥0), LipschitzWith L φ → HasCompactSupport φ →
        (∫ x, f x * div s φ x) = -(∫ x, ⟪φ x,grad s f x⟫)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space n → ℝ) D σ, Integrable f → ClassicalPolar f D σ →
      Integrable (jump s f) (pairVolume n) ∧
      (∫ x, ‖f x‖) + seminorm s f ≤ C * BVnorm f D ∧
      LocallyIntegrable (measurePotential s D.variation σ) volume ∧
      ∀ᵐ y, Integrable (fun x => riesz s (y-x) • σ x) D.variation ∧
        grad s f y = (normalization n s / ((n:ℝ)+s-1)) •
          ∫ x, ‖y-x‖^(1-(n:ℝ)-s) • σ x ∂D.variation := by
  constructor
  · intro f hf hj
    obtain ⟨hg,hb,hp⟩ := jumpsDensity hs hs' hf hj
    have hD := polarOfRepresentation hg
    refine ⟨hg.1,(boundedTests hD).1,hD,?_,hp⟩
    intro F hF
    obtain ⟨h₁,h₂⟩ := variationIdentity hF hg
    refine ⟨h₁,?_⟩
    rw [h₂,Measure.real_def,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← integral_norm_eq_lintegral_eNorm hg.1.1]
    exact hb
  refine ⟨1+|classicalCost n s|,by positivity,?_⟩
  intro f D σ hf hD
  let _ := hD.1
  obtain ⟨hj,hb⟩ := classicalJumps hs hs' hf hD
  obtain ⟨hl,ha⟩ := potentialLocal hs hs' hD.2.1
  refine ⟨hj,?_,hl,?_⟩
  · have hv : 0 ≤ BVnorm f D := add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      ENNReal.toReal_nonneg
    rw [add_mul,one_mul]
    exact add_le_add (le_add_of_nonneg_right ENNReal.toReal_nonneg)
      (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hv))
  exact ha.and (gradientPotential hs hs' hf hD (jumpsDensity hs hs' hf hj).1)

#print axioms embeddingsBV

end Inversion

end NonLocalLib.Application.C10
