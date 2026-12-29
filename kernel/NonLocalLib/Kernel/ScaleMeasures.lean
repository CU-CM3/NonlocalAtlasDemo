module
public import NonLocalLib.Kernel.ScaleTraces
public import NonLocalLib.Kernel.PrimitiveJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dilation on Lebesgue and counting measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

variable {r : ℝ}

theorem scale_measure (hr : 0 < r) :
    MeasurePreserving (fun t => r * t) volume (ENNReal.ofReal r⁻¹ • (volume : Measure ℝ)) := by
  exact ⟨(measurable_const.mul measurable_id),
    (Real.map_volume_mul_left hr.ne').trans (by rw [abs_of_pos (inv_pos.mpr hr)])⟩

theorem scale_count (hr : 0 < r) {S : Set ℝ} (hm : MeasurableSet S) :
    MeasurePreserving (fun t => r*t) (Measure.count.restrict ((fun t => r*t) ⁻¹' S))
      (Measure.count.restrict S) := by
  have hh : MeasurePreserving (fun t => r*t) Measure.count Measure.count := by
    refine ⟨measurable_const.mul measurable_id,?_⟩
    ext T ht
    let L := MeasurableEquiv.mulLeft₀ r hr.ne'
    change Measure.map (⇑L) _ _ = _
    rw [Measure.map_apply L.measurable ht,← Measure.count_injective_image L.injective,L.image_preimage]
  exact hh.restrict_preimage hm

theorem scale_primitive (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c)
    (h : MeasurePreserving (fun x => r * x) μ (ENNReal.ofReal c • ν)) (g : ℝ → ℝ) (t : ℝ) :
    cumulative μ (rescale r g) t = r * (c * cumulative ν g (r*t)) := by
  have he : (fun x => r*x) ⁻¹' Iio (r*t) = Iio t := by
    ext y
    exact mul_lt_mul_iff_right₀ hr
  have hh := h.restrict_preimage (measurableSet_Iio (a:=r*t))
  rw [he,Measure.restrict_smul] at hh
  have hI := hh.integral_comp (MeasurableEquiv.mulLeft₀ r hr.ne').measurableEmbedding g
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul] at hI
  unfold cumulative rescale
  rw [integral_const_mul,hI]

theorem scale_density (hr : 0 < r) (f : ℝ → ℝ) (t : ℝ) :
    cumulative volume (fun x => r^2 * f (r*x)) t = r * cumulative volume f (r*t) := by
  have h := scale_primitive hr (inv_pos.mpr hr).le (scale_measure hr) f t
  rw [mul_inv_cancel_left₀ hr.ne'] at h
  rw [← h,cumulative,cumulative]
  simp_rw [sq,mul_assoc,rescale]
  rw [integral_const_mul]

#print axioms scale_measure
#print axioms scale_count
#print axioms scale_primitive
#print axioms scale_density

end NonLocalLib.Kernel.Slicing
