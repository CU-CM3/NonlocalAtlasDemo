module

public import NonLocalLib.Application.H7SideSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition of two positive orders of one-sided integration
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}

namespace Slide
variable (S : Slide H)

omit [CompleteSpace H] in
theorem triangle_integral (hp : 0 < p) (hq : 0 < q) (u : H) :
    Integrable (Function.uncurry (fun r y => tri p q r y • S.move y u))
      (segment.prod segment) := by
  have hm : StronglyMeasurable (fun z : ℝ × ℝ => S.move z.2 u) :=
    ((S.cont u).comp continuous_snd).stronglyMeasurable
  refine ((tri_prod hp hq).norm.mul_const ‖u‖).mono'
    ((tri_meas p q).stronglyMeasurable.smul hm).aestronglyMeasurable ?_
  have ha : ∀ᵐ z ∂segment.prod segment, z.2 ∈ Ioc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ:=segment) (ν:=segment)).ae
      (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ha] with z hz
  simp only [Function.uncurry,norm_smul]
  exact mul_le_mul_of_nonneg_left (S.short _ hz.1.le u) (norm_nonneg _)

theorem compose (hp : 0 < p) (hq : 0 < q) (u : H) :
    S.potential p (S.potential q u) = betaValue p q • S.potential (p+q) u := by
  let f (r y : ℝ) := tri p q r y • S.move y u
  have h : S.potential p (S.potential q u) = ∫ r, ∫ y, f r y ∂segment ∂segment := by
    rw [potential,intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (S.horizontal p hq hr u).symm
  rw [h,integral_integral_swap (S.triangle_integral hp hq u),potential,
    intervalIntegral.integral_of_le zero_le_one,← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  simp only [integral_smul_const,vertical hy,field,mul_smul]
  exact smul_comm _ _ _

#print axioms compose

end Slide

end NonLocalLib.Application.H7.OneSided
