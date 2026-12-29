module
public import NonLocalLib.Application.P18Neighborhood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The trajectory on the body and its zero extension have exactly the same L² metric
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

open NonLocalLib.Application.P18.Sections

theorem whole_mem (ho : IsOpen D) (v : SliceField D ℝ) :
    MemLp (zeroOutside v) 2 volume :=
  (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr (Lp.memLp v)

def whole (ho : IsOpen D) (v : SliceField D ℝ) : State :=
  (whole_mem ho v).toLp _

theorem whole_eq (ho : IsOpen D) (v : SliceField D ℝ) :
    ⇑(whole ho v) =ᵐ[volume] zeroOutside v := (whole_mem ho v).coeFn_toLp

theorem whole_zero (ho : IsOpen D) (v : SliceField D ℝ) :
    ∀ᵐ y ∂volume.restrict Dᶜ, whole ho v y = 0 := by
  filter_upwards [ae_restrict_mem ho.measurableSet.compl,ae_restrict_of_ae (whole_eq ho v)]
    with y hy hz
  exact hz.trans (indicator_of_notMem hy _)

theorem whole_iso (ho : IsOpen D) : Isometry (whole ho) := by
  apply Isometry.of_dist_eq
  intro v w
  have he : ((⇑(whole ho v)) - (⇑(whole ho w))) =ᵐ[volume] D.indicator ((⇑v)-(⇑w)) := by
    filter_upwards [whole_eq ho v,whole_eq ho w] with y hy hy'
    rw [Pi.sub_apply,hy,hy']
    by_cases h : y ∈ D <;> simp [zeroOutside,h]
  rw [Lp.dist_def,Lp.dist_def,eLpNorm_congr_ae he,
    eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet]

theorem whole_time (ho : IsOpen D) {I : Set ℝ} {v : ℝ → SliceField D ℝ}
    {w : ℕ → ℝ → SliceField D ℝ} (hc : ContinuousOn v I)
    (hl : TendstoUniformlyOn w v atTop I) :
    ContinuousOn (whole ho ∘ v) I ∧
    TendstoUniformlyOn (fun n => whole ho ∘ w n) (whole ho ∘ v) atTop I := by
  refine ⟨(whole_iso ho).continuous.comp_continuousOn hc,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε] with n hn t ht
  simpa only [Function.comp_apply,(whole_iso ho).dist_eq] using hn t ht

#print axioms whole_mem
#print axioms whole_eq
#print axioms whole_zero
#print axioms whole_iso
#print axioms whole_time

end NonLocalLib.Application.P18.ScalarSections
