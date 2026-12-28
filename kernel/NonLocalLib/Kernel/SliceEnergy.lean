module

public import NonLocalLib.Kernel.SlicePotential
public import NonLocalLib.Kernel.SliceGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The actual finite-difference energy on an open slice -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}

/-- Work with representatives on the line. At steps crossing the
boundary, the exterior value is allowed to be arbitrary. -/
def rate (f : ℝ → ℝ) (h : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  f ((v (x+h)-v x)^2/h) / h

def action (D : Set ℝ) (f : ℝ → ℝ) (h : ℝ) (v : ℝ → ℝ) :=
  ∫ x in D, rate f h v x

def clip (M t : ℝ) := max (-M) (min M t)

def bounded (D : Set ℝ) (M : ℝ) (v : ℝ → ℝ) := D.indicator (fun t => clip M (v t))

theorem clip_id {t : ℝ} (ht : |t| ≤ M) : clip M t = t := by
  rw [clip,min_eq_right (abs_le.mp ht).2,max_eq_right (abs_le.mp ht).1]

theorem clip_dist (M x y : ℝ) : |clip M x - clip M y| ≤ |x-y| := by
  unfold clip
  simp only [abs_eq_max_neg,max_def,min_def]
  grind

theorem bounded_abs (hM : 0 ≤ M) (D : Set ℝ) (v : ℝ → ℝ) (x : ℝ) :
    |bounded D M v x| ≤ M := by
  by_cases hx : x ∈ D
  · rw [bounded,indicator_of_mem hx]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  · rwa [bounded,indicator_of_notMem hx,abs_zero]

theorem bounded_meas (hD : MeasurableSet D) (hv : Measurable v) (M : ℝ) :
    Measurable (bounded D M v) :=
  (measurable_const.max (measurable_const.min hv)).indicator hD

theorem bounded_eq (hD : MeasurableSet D) (ht : ∀ᵐ x ∂volume.restrict D, |v x| ≤ M) :
    bounded D M v =ᵐ[volume] D.indicator v := by
  filter_upwards [ae_restrict_iff' hD |>.mp ht] with x hx
  by_cases h : x ∈ D
  · rw [bounded,indicator_of_mem h,indicator_of_mem h]
    exact clip_id (hx h)
  · rw [bounded,indicator_of_notMem h,indicator_of_notMem h]

theorem Potential.rate_pos (H : Potential f a b) (hh : 0 < h) (v : ℝ → ℝ) (x : ℝ) :
    0 ≤ rate f h v x := div_nonneg (H.nonneg (by positivity)) hh.le

theorem Potential.integrable (H : Potential f a b) (hh : 0 < h)
    (hD : MeasurableSet D) (hd : D ⊆ Ioo A B) (hv : Measurable v) :
    Integrable (D.indicator (rate f h v)) := by
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
        exact (measure_mono hd).trans_lt measure_Ioo_lt_top⟩
  have hm : Measurable (rate f h v) :=
    (H.measurable.comp ((((hv.comp (measurable_id.add_const h)).sub hv).pow_const 2).div_const h)).div_const h
  rw [integrable_indicator_iff hD]
  apply (integrable_const (μ := volume.restrict D) (b/h)).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (H.rate_pos hh v x)]
  exact div_le_div_of_nonneg_right (H.le (by positivity)) hh.le

#print axioms clip_id
#print axioms clip_dist
#print axioms bounded_abs
#print axioms bounded_eq
#print axioms Potential.integrable
end NonLocalLib.Kernel.SliceLimit
