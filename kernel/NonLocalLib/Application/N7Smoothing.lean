module

public import NonLocalLib.Application.N7Interior
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Positivity

/-!
# N7 · Nonlocal smoothing with a nonsmooth cutoff sphere

Differentiate the convolution, never the zero-extended solution.
A bounded kernel gradient can jump on the cutoff sphere and at the
origin. All differentiability and continuity requirements on the
gradient are imposed only almost everywhere.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7Interior
open Set MeasureTheory Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure Profile (k : E → ℝ) (G : E → E →L[ℝ] ℝ) (L : ℝ≥0) : Prop where
  lip : LipschitzWith L k
  grad : StronglyMeasurable G
  good : ∀ᵐ z, HasFDerivAt k (G z) z ∧ ContinuousAt G z ∧ ‖G z‖ ≤ L

variable {u k : E → ℝ} {G : E → E →L[ℝ] ℝ} {L : ℝ≥0}

def integralRow (u k : E → ℝ) (x : E) := ∫ y, u y * k (x-y)
def gradientRow (u : E → ℝ) (G : E → E →L[ℝ] ℝ) (x y : E) := u y • G (x-y)

lemma reflected {p : E → Prop} (x : E) (a : ∀ᵐ z, p z) : ∀ᵐ y, p (x-y) := by
  exact (Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving.ae a

lemma gradient_meas (hu : Integrable u) (kG : Profile k G L) (x : E) :
    AEStronglyMeasurable (gradientRow u G x) volume :=
  hu.aestronglyMeasurable.smul
    (kG.grad.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable

lemma row_deriv (hu : Integrable u) (kG : Profile k G L)
    (rows : ∀ x, Integrable fun y => u y * k (x-y)) (x : E) :
    HasFDerivAt (integralRow u k) (∫ y, gradientRow u G x y) x := by
  have b : Integrable (fun y => ‖u y‖ * (L:ℝ)) := hu.norm.mul_const _
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun z y => u y * k (z-y)) (F' := gradientRow u G x)
    (s := univ) univ_mem (fun z _ => (rows z).aestronglyMeasurable)
    (rows x) (gradient_meas hu kG x) ?_ b ?_).2
  · filter_upwards with y
    intro z _
    have e := kG.lip.norm_sub_le (z-y) (x-y)
    rw [sub_sub_sub_cancel_right] at e
    rw [← mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left e (norm_nonneg _)
  · filter_upwards [reflected x kG.good] with y h
    have e := (h.1.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).const_smul (u y)
    simp only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] at e
    exact e

theorem smoothed (hu : Integrable u) (kG : Profile k G L)
    (rows : ∀ x, Integrable fun y => u y * k (x-y)) :
    ContDiff ℝ 1 (integralRow u k) := by
  have d := row_deriv hu kG rows
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (d x).differentiableAt,?_⟩
  rw [show fderiv ℝ (integralRow u k) = fun x => ∫ y, gradientRow u G x y from
    funext fun x => (d x).fderiv]
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_integral_filter_of_dominated_convergence
    (F := gradientRow u G) (fun y => ‖u y‖ * (L:ℝ))
    (Eventually.of_forall (gradient_meas hu kG)) ?_ (hu.norm.mul_const _) ?_
  · refine Eventually.of_forall fun z => ?_
    filter_upwards [reflected z kG.good] with y h
    rw [gradientRow,norm_smul]
    exact mul_le_mul_of_nonneg_left h.2.2 (norm_nonneg _)
  · filter_upwards [reflected x kG.good] with y h
    exact tendsto_const_nhds.smul (h.2.1.tendsto.comp (tendsto_id.sub_const y))

end NonLocalLib.Application.N7Interior
