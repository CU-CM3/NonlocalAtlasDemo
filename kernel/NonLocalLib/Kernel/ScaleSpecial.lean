module
public import NonLocalLib.Kernel.SpecialLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling the local primitive and total variation of a section
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

variable {U S : Set ℝ} {r : ℝ}

theorem scale_derivative_ae (hr : 0 < r) {x : ℝ} :
    Tendsto (fun t => r*t) (𝓝 x ⊓ ae (volume : Measure ℝ)) (𝓝 (r*x) ⊓ ae volume) :=
  (show Tendsto (fun t => r*t) (𝓝 x) (𝓝 (r*x)) from
    (continuous_const.mul continuous_id).continuousAt).inf
    (Measure.quasiMeasurePreserving_smul volume hr.ne').tendsto_ae

theorem SpecialLine.scale (h : SpecialLine U S w f g) (hr : 0 < r) :
    SpecialLine (stretchSet r U) (stretchSet r S) (rescale r w)
      (stretchDensity r f) (rescale r g) := by
  have hc := scale_count hr h.countable.measurableSet
  refine ⟨h.domain.preimage (continuous_const.mul continuous_id),
    scale_int hr h.domain.measurableSet h.integrable,?_,fun _ ht => h.inside ht,
    ((scale_measure hr).integrable_comp_of_integrable
      (h.volume.smul_measure ENNReal.ofReal_ne_top)).const_mul _,
    fun x hx => by rw [stretchDensity,h.supported _ hx,mul_zero],
    (hc.integrable_comp_of_integrable h.surface).const_mul _,?_⟩
  · exact h.countable.preimage (fun _ _ h => mul_left_cancel₀ hr.ne' h)
  intro x hx
  obtain ⟨c,ht⟩ := h.primitive (r*x) hx
  refine ⟨r*c,?_⟩
  filter_upwards [(scale_derivative_ae hr).eventually ht] with t h₁
  have hm : MeasurePreserving (fun t => r*t) (Measure.count.restrict (stretchSet r S))
      (ENNReal.ofReal 1 • Measure.count.restrict S) := by simpa only [stretchSet,ENNReal.ofReal_one,one_smul] using hc
  unfold stretchDensity
  rw [scale_density hr,scale_primitive hr zero_le_one hm,rescale,h₁,one_mul]
  ring

theorem scale_variation (hr : 0 < r) (hS : MeasurableSet S) (f g : ℝ → ℝ) :
    lineVariation (stretchSet r S) (stretchDensity r f) (rescale r g) =
      r * lineVariation S f g := by
  have hm := (scale_measure hr).integral_comp
    (MeasurableEquiv.mulLeft₀ r hr.ne').measurableEmbedding (fun t => ‖f t‖)
  have hc := (scale_count hr hS).integral_comp
    (MeasurableEquiv.mulLeft₀ r hr.ne').measurableEmbedding (fun t => ‖g t‖)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr hr).le,smul_eq_mul] at hm
  unfold lineVariation stretchSet stretchDensity rescale
  simp_rw [norm_mul,Real.norm_of_nonneg (sq_nonneg r),Real.norm_of_nonneg hr.le]
  rw [integral_const_mul,integral_const_mul,hm,hc]
  field_simp

#print axioms scale_derivative_ae
#print axioms SpecialLine.scale
#print axioms scale_variation

end NonLocalLib.Kernel.Slicing
