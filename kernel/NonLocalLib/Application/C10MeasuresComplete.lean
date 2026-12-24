module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10MeasuresRepresentation
public import NonLocalLib.Application.C10RoundTwoMeasures
public import NonLocalLib.Application.C10RoundTwo
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Derivative

variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}
variable {μ ν : Measure (Space n)} {u v : Space n → Space n}
variable {D F : VectorMeasure (Space n) (Space n)}

/-- An integral density representation of (3.1) with respect to the
actual total variation of a vector measure. Finiteness and unit norm
are checked against that measure, including in the zero case. -/
def Polar (s : ℝ) (f : Space n → ℝ) (D : VectorMeasure (Space n) (Space n)) : Prop :=
  IsFiniteMeasure D.variation ∧ ∃ v, represents s f D.variation v ∧
    (∀ᵐ x ∂D.variation, ‖v x‖ = 1) ∧ D = D.variation.withDensityᵥ v

theorem vectorUnique [SigmaFinite μ] [SigmaFinite ν]
    (hu : represents s f μ u) (hv : represents s f ν v) :
    μ.withDensityᵥ u = ν.withDensityᵥ v := by
  ext S hS
  rw [withDensityᵥ_apply hu.1 hS,withDensityᵥ_apply hv.1 hS,representationSets hu hv]

theorem normalize (x : Space n) : ‖x‖ₑ.toReal • (‖x‖⁻¹ • x) = x := by
  by_cases h : x = 0
  · simp [h]
  · rw [toReal_eNorm,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

theorem polarOfRepresentation [SigmaFinite μ] (hu : represents s f μ u) :
    Polar s f (μ.withDensityᵥ u) := by
  let v := fun x => ‖u x‖⁻¹ • u x
  let w := fun x => ‖u x‖ₑ
  have hm : AEMeasurable w μ := hu.1.aemeasurable.eNorm
  have ht : ∀ᵐ x ∂μ, w x < ⊤ := ae_of_all _ fun _ => eNorm_ne_top.lt_top
  have he : (fun x => (w x).toReal • v x) = u := funext fun x => normalize (u x)
  have hi : IsFiniteMeasure (μ.withDensity w) :=
    isFiniteMeasure_withDensity (hasFiniteIntegral_iff_eNorm.mp hu.1.hasFiniteIntegral).ne
  have hv : represents s f (μ.withDensity w) v := by
    constructor
    · rw [integrable_withDensity_iff_integrable_smul₀' hm ht,he]
      exact hu.1
    intro φ hd hc
    rw [hu.2 φ hd hc,integral_withDensity_eq_integral_toReal_smul₀ hm ht]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul,← real_inner_smul_right,show (w x).toReal • v x = u x from normalize (u x)]
  unfold Polar
  rw [Measure.variation_withDensityᵥ hu.1]
  refine ⟨hi,v,hv,?_,vectorUnique hu hv⟩
  apply (ae_withDensity_iff' hm).mpr
  filter_upwards with x hx
  have hx' : u x ≠ 0 := mt eNorm_eq_zero.mpr hx
  rw [show v x = ‖u x‖⁻¹ • u x from rfl,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')]

#print axioms polarOfRepresentation

theorem polarUnique (hD : Polar s f D) (hF : Polar s f F) : D = F := by
  obtain ⟨hD,u,hu,_,he⟩ := hD
  obtain ⟨hF,v,hv,_,he'⟩ := hF
  exact he.trans ((vectorUnique hu hv).trans he'.symm)

theorem variationIdentity (hD : Polar s f D) (hv : represents s f volume v) :
    D = volume.withDensityᵥ v ∧ D.variation = volume.withDensity (fun x => ‖v x‖ₑ) := by
  have he := polarUnique hD (polarOfRepresentation hv)
  exact ⟨he,by rw [he,Measure.variation_withDensityᵥ hv.1]⟩

#print axioms variationIdentity

theorem boundedTests (hD : Polar s f D) :
    BddAbove (tests s f) ∧ sSup (tests s f) ≤ D.variation.real univ := by
  obtain ⟨hD,v,hv,hn,_⟩ := hD
  exact variationFromPolar _ v hv.1.aestronglyMeasurable (hn.mono fun _ hx => hx.le) hv.2

/-- Distributional Sobolev membership, in equations (3.27) and (3.1). -/
def WeakL1 (s : ℝ) (f : Space n → ℝ) :=
  Integrable f ∧ ∃ g, represents s f volume g

/-- The criterion for any polar representative, with equality of
vector measures, hence on all Borel sets. -/
theorem criterion (hf : Integrable f) (hD : Polar s f D) :
    (WeakL1 s f ↔ D.variation ≪ volume) ∧
    ∀ g, represents s f volume g →
      D = volume.withDensityᵥ g ∧ D.variation = volume.withDensity (fun x => ‖g x‖ₑ) := by
  refine ⟨?_,fun _ hg => variationIdentity hD hg⟩
  constructor
  · rintro ⟨_,g,hg⟩
    rw [(variationIdentity hD hg).2]
    exact withDensity_absolutelyContinuous _ _
  · intro hac
    obtain ⟨hD,v,hv,_,_⟩ := hD
    exact ⟨hf,_,(changeReference hv hac).1⟩

theorem weakIffExists :
    WeakL1 s f ↔ Integrable f ∧ BddAbove (tests s f) ∧
      ∃ D, Polar s f D ∧ D.variation ≪ volume := by
  constructor
  · rintro ⟨hf,g,hg⟩
    have hp := polarOfRepresentation hg
    exact ⟨hf,(boundedTests hp).1,_,hp,(criterion hf hp).1.mp ⟨hf,g,hg⟩⟩
  · rintro ⟨hf,_,D,hD,hac⟩
    exact (criterion hf hD).1.mpr hac

#print axioms criterion
#print axioms weakIffExists

/-- A uniform bound on smooth tests yields a unique derivative in
the form (3.1), with finite total variation. -/
theorem uniqueDerivative [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f)) : ∃! D, Polar s f D := by
  obtain ⟨ρ,hρ,v,hv⟩ := representationOfBounds hs hs' hf hb
  exact ⟨_,polarOfRepresentation hv,fun _ hF => polarUnique hF (polarOfRepresentation hv)⟩

#print axioms uniqueDerivative

-- claim: C10-t3-25@1
/-- Theorem 3.25, p. 27. Starting with the smooth-test bound of
Definition 3.1, construct the unique finite vector Radon measure
satisfying (3.1) in polar coordinates. Membership in S^{s,1} is
equivalent to absolute continuity of its total variation. For every
weak gradient, identify both the vector measure and its variation
with the corresponding densities against Lebesgue measure. -/
theorem fractionalGradientCriterion [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f)) :
    ∃ D, Polar s f D ∧ (∀ F, Polar s f F → F = D) ∧ D.variation.Regular ∧
      (WeakL1 s f ↔ D.variation ≪ volume) ∧
      ∀ g, represents s f volume g →
        D = volume.withDensityᵥ g ∧ D.variation = volume.withDensity (fun x => ‖g x‖ₑ) := by
  obtain ⟨D,hD,huniq⟩ := uniqueDerivative hs hs' hf hb
  have : IsFiniteMeasure D.variation := hD.1
  exact ⟨D,hD,huniq,inferInstance,criterion hf hD⟩

#print axioms fractionalGradientCriterion

end Derivative

end NonLocalLib.Application.C10
