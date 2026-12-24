module

public import NonLocalLib.Application.C10
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}

/-- Test characterization with a vector density relative to μ. -/
def represents (s : ℝ) (f : Space n → ℝ) (μ : Measure (Space n))
    (v : Space n → Space n) : Prop :=
  Integrable v μ ∧ ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, f x * div s φ x) = -(∫ x, ⟪φ x,v x⟫ ∂μ)

/-- Move a representation to a dominating reference measure. -/
theorem changeReference {μ ν : Measure (Space n)} [SigmaFinite μ] [SigmaFinite ν]
    {v : Space n → Space n} (hv : represents s f μ v) (h : μ ≪ ν) :
    represents s f ν (fun x => (μ.rnDeriv ν x).toReal • v x) ∧
    ∀ S : Set (Space n), (∫ x in S, v x ∂μ) =
      ∫ x in S, (μ.rnDeriv ν x).toReal • v x ∂ν := by
  have hm := μ.measurable_rnDeriv ν
  have ht := μ.rnDeriv_lt_top ν
  have he := μ.withDensity_rnDeriv_eq ν h
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← integrable_withDensity_iff_integrable_smul' hm ht,he]
    exact hv.1
  · intro φ hd hc
    rw [hv.2 φ hd hc]
    have e := integral_withDensity_eq_integral_toReal_smul hm ht (fun x => ⟪φ x,v x⟫)
    rw [he] at e
    simp only [real_inner_smul_right,smul_eq_mul,e]
  · intro S
    have e := setIntegral_withDensity_eq_setIntegral_toReal_smul' S hm
      (ae_restrict_of_ae ht) v
    rw [he] at e
    exact e

theorem representationUnique {μ : Measure (Space n)} {v w : Space n → Space n}
    (hv : represents s f μ v) (hw : represents s f μ w) :
    v =ᵐ[μ] w := by
  apply ae_eq_of_integral_contDiff_smul_eq hv.1.locallyIntegrable hw.1.locallyIntegrable
  intro ψ hd hc
  apply ext_inner_left ℝ
  intro e
  let φ := fun x => ψ x • e
  have hφ : ContDiff ℝ ∞ φ := hd.smul contDiff_const
  have hφ' : HasCompactSupport φ := hc.smul_right (f':=fun _ => e)
  have hi := hv.1.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hd.continuous hc
  have hi' := hw.1.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hd.continuous hc
  have hh := neg_injective ((hv.2 φ hφ hφ').symm.trans (hw.2 φ hφ hφ'))
  rw [← integral_inner hi,← integral_inner hi']
  simpa only [φ,real_inner_smul_left,real_inner_smul_right] using hh

/-- Two possibly singular representations agree on every measurable set.
Test scalar cutoffs against arbitrary constant vectors over μ + ν. -/
theorem representationSets {μ ν : Measure (Space n)} [SigmaFinite μ] [SigmaFinite ν]
    {v w : Space n → Space n} (hv : represents s f μ v) (hw : represents s f ν w)
    (S : Set (Space n)) : (∫ x in S, v x ∂μ) = ∫ x in S, w x ∂ν := by
  have hm : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have hn : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le)
  obtain ⟨h₁,h₁'⟩ := changeReference hv hm
  obtain ⟨h₂,h₂'⟩ := changeReference hw hn
  rw [h₁' S,h₂' S]
  exact integral_congr_ae (ae_restrict_of_ae (representationUnique h₁ h₂))

theorem polarAbsoluteContinuity {μ : Measure (Space n)} [IsFiniteMeasure μ]
    {v w : Space n → Space n} (hv : represents s f μ v)
    (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) (hw : represents s f volume w) : μ ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro S _ hS
  have hz : v =ᵐ[μ.restrict S] 0 := by
    apply hv.1.integrableOn.integrable.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro T hT _
    rw [Measure.restrict_restrict hT,representationSets hv hw,
      Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_right hS)]
    simp
  have hf : ∀ᵐ _ ∂μ.restrict S, False := by
    filter_upwards [hz,ae_restrict_of_ae hn] with x hx hx'
    simp [hx] at hx'
  simpa [ae_iff] using hf

-- claim: C10-t3-25@1
/-- Theorem 3.25, p. 27. Take the fractional BV datum in its polar
representation (Theorem 3.2), so μ = |D^s f| and v has unit norm μ-a.e.
An integrable weak fractional gradient exists exactly when μ is absolutely
continuous. Every weak gradient then represents D^s f on every Borel set.
The proof changes the reference measure and separates distributions by
smooth vector tests. It does not require a smoothness assumption on f. -/
theorem weakGradientCriterion (hf : Integrable f)
    (μ : Measure (Space n)) [IsFiniteMeasure μ] (v : Space n → Space n)
    (hv : represents s f μ v) (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) :
    ((Integrable f ∧ ∃ w, represents s f volume w) ↔ μ ≪ volume) ∧
    ∀ w, represents s f volume w → ∀ S : Set (Space n),
      (∫ x in S, v x ∂μ) = ∫ x in S, w x := by
  refine ⟨⟨?_,?_⟩,fun _ hw => representationSets hv hw⟩
  · rintro ⟨_,w,hw⟩
    exact polarAbsoluteContinuity hv hn hw
  · intro h
    exact ⟨hf,_,(changeReference hv h).1⟩

#print axioms weakGradientCriterion

-- claim: C10-t3-30@1
/-- Theorem 3.30, p. 29, singular-gradient obstruction from an interval.
In dimension one, take the transfer identity of Lemma 3.28 for the
indicator of the unit interval as input. Integrate the classical
derivative to exhibit the endpoint dipole, prove bounded fractional
variation and rule out every L¹ weak gradient by the atom at zero.
Construction of the fractional power in Lemma 3.28 and higher dimensions
are separate. -/
theorem intervalObstruction (s : ℝ) {e : Space 1} (he : ‖e‖ = 1)
    (f : Space 1 → ℝ) (hf : Integrable f)
    (ht : ∀ φ : Space 1 → Space 1, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * div s φ x) = ∫ t in (0:ℝ)..1, deriv (fun a : ℝ => ⟪φ (a • e),e⟫) t) :
    Integrable f ∧ BddAbove (tests s f) ∧ ¬ ∃ g, represents s f volume g := by
  have he' : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he];norm_num)
  have action (φ : Space 1 → Space 1) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      (∫ x, f x * div s φ x) = ⟪φ e,e⟫ - ⟪φ 0,e⟫ := by
    let F := fun a : ℝ => ⟪φ (a • e),e⟫
    have hF : ContDiff ℝ 1 F := by
      have hφ : ContDiff ℝ 1 φ := hd.of_le (by simp)
      exact (hφ.comp (show ContDiff ℝ 1 (fun a : ℝ => a • e) by fun_prop)).inner ℝ contDiff_const
    rw [ht φ hd hc]
    have h := intervalIntegral.integral_deriv_eq_sub
      (f:=F) (a:=(0:ℝ)) (b:=1) (fun x _ => hF.differentiable (by simp) x)
      (hF.continuous_deriv (by simp) |>.intervalIntegrable 0 1)
    simpa [F] using h
  refine ⟨hf,⟨2,?_⟩,?_⟩
  · rintro _ ⟨φ,hd,hc,hn,rfl⟩
    rw [action φ hd hc]
    have b (x : Space 1) : |⟪φ x,e⟫| ≤ 1 := by
      apply (abs_real_inner_le_norm _ _).trans
      rw [he,mul_one]
      exact hn _
    linarith [(abs_le.mp (b e)).2,(abs_le.mp (b 0)).1]
  · rintro ⟨g,hg⟩
    let μ := Measure.dirac (0:Space 1) + Measure.dirac e
    let v : Space 1 → Space 1 := fun x => if x = 0 then e else -e
    have hv : represents s f μ v := by
      constructor
      · exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
      · intro φ hd hc
        rw [action φ hd hc]
        unfold μ
        rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
          integral_dirac,integral_dirac]
        simp [v,he']
        ring
    have hn : ∀ᵐ x ∂μ, ‖v x‖ = 1 := by
      filter_upwards with x
      unfold v
      split <;> simp [he]
    have hs := polarAbsoluteContinuity hv hn hg (measure_singleton (0:Space 1))
    simp [μ] at hs

#print axioms intervalObstruction

end NonLocalLib.Application.C10
