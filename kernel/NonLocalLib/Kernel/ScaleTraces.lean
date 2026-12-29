module
public import NonLocalLib.Kernel.MoveSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing the speed of an oriented line and scaling its displacement reading
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

variable {r : ℝ} {U V : Set ℝ}
def rescale (r : ℝ) (w : ℝ → ℝ) := fun x => r * w (r*x)

theorem scale_limits (hr : 0 < r) (t : ℝ) :
    Tendsto (fun x => r*x) (leftSide t) (leftSide (r*t)) ∧
    Tendsto (fun x => r*x) (rightSide t) (rightSide (r*t)) := by
  have h : Tendsto (fun x => r*x) (ae (volume : Measure ℝ)) (ae volume) :=
    (Measure.quasiMeasurePreserving_smul volume hr.ne').tendsto_ae
  have ht : Tendsto (fun x => r*x) (𝓝 t) (𝓝 (r*t)) := (continuous_const.mul continuous_id).continuousAt
  exact ⟨(tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_lt_mul_of_pos_left (show x < t from hx) hr⟩).inf h,
    (tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_lt_mul_of_pos_left (show t < x from hx) hr⟩).inf h⟩

theorem scale_jump (hr : 0 < r) (ht : r*t ∈ jumps U w)
    (hu : t ∈ V) : t ∈ jumps V (rescale r w) := by
  obtain ⟨_,l,y,hl,hy,h⟩ := ht
  exact ⟨hu,r*l,r*y,(hl.comp (scale_limits hr t).1).const_mul _,
    (hy.comp (scale_limits hr t).2).const_mul _,fun he => h (mul_left_cancel₀ hr.ne' he)⟩

theorem scale_jumps (hr : 0 < r) (U : Set ℝ) (w : ℝ → ℝ) :
    jumps ((fun t => r*t) ⁻¹' U) (rescale r w) = (fun t => r*t) ⁻¹' jumps U w := by
  ext t
  constructor
  · intro ht
    have he : r⁻¹ * (r*t) = t := inv_mul_cancel_left₀ hr.ne' _
    have hu := scale_jump (t:=r*t) (inv_pos.mpr hr) (he.symm ▸ ht : r⁻¹ * (r*t) ∈
      jumps ((fun t => r*t) ⁻¹' U) (rescale r w)) (show r*t ∈ U from ht.1)
    have hw : rescale r⁻¹ (rescale r w) = w := by
      ext x
      simp only [rescale,mul_inv_cancel_left₀ hr.ne',inv_mul_cancel_left₀ hr.ne']
    rw [hw] at hu
    exact hu
  exact fun ht => scale_jump hr ht ht.1

theorem scale_slope (hr : 0 < r) (hf : EssentialDerivAt w b (r*t)) :
    EssentialDerivAt (rescale r w) (r^2*b) t := by
  have ht : Tendsto (fun x => r*x) (𝓝 t) (𝓝 (r*t)) := (continuous_const.mul continuous_id).continuousAt
  have hh : Tendsto (fun x => r*x) (𝓝[≠] t) (𝓝[≠] (r*t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun h => hy (mul_left_cancel₀ hr.ne' h)⟩
  have hu : Tendsto (fun x => r*x) (ae (volume : Measure ℝ)) (ae volume) :=
    (Measure.quasiMeasurePreserving_smul volume hr.ne').tendsto_ae
  apply (((show Tendsto _ _ _ from hf).comp (hh.inf hu)).const_mul (r^2)).congr
  intro x
  simp only [slope_def_field,Function.comp_apply,rescale,← mul_sub]
  rw [div_mul_eq_div_div,← mul_div_assoc]
  field_simp

#print axioms scale_limits
#print axioms scale_jump
#print axioms scale_jumps
#print axioms scale_slope

end NonLocalLib.Kernel.Slicing
