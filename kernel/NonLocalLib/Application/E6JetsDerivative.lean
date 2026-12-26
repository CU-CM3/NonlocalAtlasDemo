module

public import NonLocalLib.Application.E6ChangeFamily
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · First jets of compactly supported tests and convolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {F G : X → ℝ} {r R : ℝ}

abbrev Values (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ℝ × (X →L[ℝ] ℝ)

def jet (F : X → ℝ) (x : X) : Values X := (F x,fderiv ℝ F x)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem regular (h : ContDiff ℝ 1 F) : Continuous (jet F) :=
  h.continuous.prodMk (h.continuous_fderiv (by norm_num))

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem compact (h : HasCompactSupport F) : HasCompactSupport (jet F) :=
  IsCompact.of_isClosed_subset (h.union (h.fderiv ℝ)) (isClosed_tsupport _) (by
    apply closure_minimal _ (isClosed_tsupport _ |>.union (isClosed_tsupport _))
    intro x hx
    by_cases h₁ : F x = 0
    · right
      apply subset_tsupport
      exact fun h₂ => hx (Prod.ext h₁ h₂)
    exact Or.inl (subset_tsupport F h₁))

variable {μ : Measure X} [μ.IsAddHaarMeasure]

def conv (μ : Measure X) (G F : X → ℝ) :=
  convolution G F (ContinuousLinearMap.lsmul ℝ ℝ) μ

theorem differentiate (hd : ContDiff ℝ 1 F) (hk : HasCompactSupport F)
    (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (x : X) :
    (∫ z, F z • jet G (x-z) ∂μ) =
      convolution G (jet F) (ContinuousLinearMap.lsmul ℝ ℝ) μ x := by
  have hf := hd.continuous.locallyIntegrable (μ := μ)
  have hg' := hg.continuous.locallyIntegrable (μ := μ)
  have h₁ := (hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hg hf x).fderiv
  have h₂ := (hk.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hg' hd x).fderiv
  have hi : Integrable (fun z => F z • jet G (x-z)) μ :=
    (hd.continuous.smul ((regular hg).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hk.smul_right)
  have hj : Integrable (fun z => G z • jet F (x-z)) μ :=
    (hg.continuous.smul ((regular hd).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hc.smul_right)
  change _ = (∫ z, G z • jet F (x-z) ∂μ)
  apply Prod.ext
  · let L := ContinuousLinearMap.fst ℝ ℝ (X →L[ℝ] ℝ)
    change L _ = L _
    rw [← L.integral_comp_comm hi,← L.integral_comp_comm hj]
    change convolution F G (ContinuousLinearMap.lsmul ℝ ℝ) μ x =
      convolution G F (ContinuousLinearMap.lsmul ℝ ℝ) μ x
    rw [← convolution_flip]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => mul_comm _ _
  let M := ContinuousLinearMap.snd ℝ ℝ (X →L[ℝ] ℝ)
  change M _ = M _
  rw [← M.integral_comp_comm hi,← M.integral_comp_comm hj]
  have he := h₁.symm.trans h₂
  rw [← convolution_flip] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  apply ContinuousLinearMap.ext
  intro v
  exact mul_comm _ _

#print axioms differentiate

end Jets

end NonLocalLib.Application.E6Continue
