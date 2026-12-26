module

public import NonLocalLib.Application.E6JetsDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Integrating compactly supported sections in the uniform topology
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

abbrev Patch (X : Type*) [NormedAddCommGroup X] (R : ℝ) := ↥(Metric.closedBall (0:X) R)
scoped instance patchCompact [ProperSpace X] (R : ℝ) : CompactSpace (Patch X R) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0:X) R)

abbrev Chart (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (R : ℝ) :=
  C(Patch X R,Values X)

def visible (R : ℝ) (hd : ContDiff ℝ 1 F) : Chart X R :=
  ⟨fun x => jet F x.val,(regular hd).comp continuous_subtypeVal⟩

def sectionAt (R : ℝ) (F : X → ℝ) (hg : ContDiff ℝ 1 G) (z : X) : Chart X R :=
  ⟨fun x => F z • jet G (x.val-z),
    (continuous_const (y := F z)).smul ((regular hg).comp (continuous_subtypeVal.sub (continuous_const (y := z))))⟩

variable {μ : Measure X} [μ.IsAddHaarMeasure]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem section_cont (R : ℝ) (hd : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G) :
    Continuous (sectionAt R F hg) := by
  have ht : Continuous (fun z : X × Patch X R => F z.1 • jet G (z.2.val-z.1)) :=
    (hd.continuous.comp continuous_fst).smul
      ((regular hg).comp ((continuous_subtypeVal.comp continuous_snd).sub continuous_fst))
  exact (⟨_,ht⟩ : C(X × Patch X R,Values X)).curry.continuous

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem section_compact (R : ℝ) (hk : HasCompactSupport F) (hg : ContDiff ℝ 1 G) :
    HasCompactSupport (sectionAt R F hg) := by
  refine IsCompact.of_isClosed_subset hk (isClosed_tsupport _) (closure_mono ?_)
  intro z hz hh
  apply hz
  apply ContinuousMap.ext
  intro x
  change F z • jet G (x.val-z) = 0
  rw [hh,zero_smul]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem simple_int {Y : Type*} [NormedAddCommGroup Y] {A : X → Y} (hc : Continuous A)
    (hk : HasCompactSupport A) : Integrable A μ := hc.integrable_of_hasCompactSupport hk

theorem section_eval [ProperSpace X] (R : ℝ) (hd : ContDiff ℝ 1 F) (hk : HasCompactSupport F)
    (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (x : Patch X R) :
    (∫ z, sectionAt R F hg z ∂μ) x =
      convolution G (jet F) (ContinuousLinearMap.lsmul ℝ ℝ) μ x.val := by
  have hi := simple_int (μ := μ) (Y := Chart X R) (A := sectionAt R F hg) (section_cont R hd hg) (section_compact R hk hg)
  exact (ContinuousMap.integral_apply (f := sectionAt R F hg) (μ := μ) hi x).trans (differentiate hd hk hg hc x.val)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem closed_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X → Y} (hc : Continuous A) (hk : HasCompactSupport A)
    (B : Submodule ℝ Y) (h : ∀ x, A x ∈ B) :
    (∫ z, A z ∂μ) ∈ B.topologicalClosure := by
  let W := B.topologicalClosure
  let Z := fun z => (⟨A z,Submodule.le_topologicalClosure B (h z)⟩ : W)
  have ht : Continuous Z := hc.subtype_mk _
  have hs : HasCompactSupport Z := by
    refine IsCompact.of_isClosed_subset hk (isClosed_tsupport _) (closure_mono ?_)
    exact fun z hz h₁ => hz (Subtype.ext h₁)
  have hi : Integrable Z μ := ht.integrable_of_hasCompactSupport hs
  have he : (∫ z, A z ∂μ) = W.subtypeL (∫ z, Z z ∂μ) := W.subtypeL.integral_comp_comm hi
  rw [he]
  exact (∫ z, Z z ∂μ).property

#print axioms section_eval
#print axioms closed_integral

end Jets

end NonLocalLib.Application.E6Continue
