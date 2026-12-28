module

public import NonLocalLib.Kernel.SliceSlab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The line measure and a joint change of variables for all directions -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}

def baseSet (e : ι → Body d) := {p : ι × Body d | p.2 ∈ slab (e p.1)}

def lineMeasure (μ : Measure ι) (e : ι → Body d) : Measure (ι × Body d) :=
  (μ.prod volume).restrict (baseSet e)

def point (e : ι → Body d) (p : ι × Body d) (t : ℝ) := p.2 + t • e p.1

def windowSet (U : Set (Body d)) (e : ι → Body d) (p : ι × Body d) :=
  (point e p) ⁻¹' U

theorem base_meas (he : Measurable e) : MeasurableSet (baseSet e) := by
  have h : Continuous (fun p : Body d × Body d => ⟪p.1,p.2⟫) := by fun_prop
  exact measurableSet_Ioo.preimage
    (h.measurable.comp (measurable_snd.prodMk (he.comp measurable_fst)))

theorem point_meas (he : Measurable e) : Measurable (Function.uncurry (point e)) :=
  measurable_fst.snd.add (measurable_snd.smul (he.comp measurable_fst.fst))

omit [MeasurableSpace ι] in
theorem window_open (hU : IsOpen U) (e : ι → Body d) (p : ι × Body d) :
    IsOpen (windowSet U e p) :=
  hU.preimage (show Continuous (point e p) by unfold point; fun_prop)

omit [MeasurableSpace ι] in
theorem window_finite (hU : Bornology.IsBounded U) (h : ∀ i, ‖e i‖ = 1)
    (p : ι × Body d) : IsFiniteMeasure (volume.restrict (windowSet U e p)) := by
  obtain ⟨K,hK⟩ := hU.exists_norm_le
  have hs : windowSet U e p ⊆ Icc (-(K+‖p.2‖)) (K+‖p.2‖) := by
    intro t ht
    have hh := (norm_sub_le (p.2+t • e p.1) p.2).trans (add_le_add (hK _ ht) le_rfl)
    rw [add_sub_cancel_left,norm_smul,h,mul_one,Real.norm_eq_abs] at hh
    exact abs_le.mp hh
  exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
            exact (measure_mono hs).trans_lt measure_Icc_lt_top⟩

def lineSum (e : ι → Body d) (F : ι × Body d → ℝ≥0∞) (p : ι × Body d) :=
  ∫⁻ t, F (p.1,point e p t)

theorem line_meas (he : Measurable e) {F : ι × Body d → ℝ≥0∞} (hf : Measurable F) :
    Measurable (lineSum e F) :=
  (hf.comp (measurable_fst.fst.prodMk (point_meas he))).lintegral_prod_right'

theorem line_change (he : Measurable e) (h : ∀ i, ‖e i‖ = 1)
    {F : ι × Body d → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, lineSum e F p ∂lineMeasure μ e) = ∫⁻ p, F p ∂μ.prod volume := by
  rw [lineMeasure,← lintegral_indicator (base_meas he),
    lintegral_prod _ ((line_meas he hf).indicator (base_meas he)).aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro i
  have hi : Measurable (fun x => F (i,x)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [← slab_change (h i) hi,← lintegral_indicator (slab_meas _)]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ slab (e i)
  · rw [Set.indicator_of_mem (show (i,y) ∈ baseSet e from hy),Set.indicator_of_mem hy]
    rfl
  · simp [Set.indicator,baseSet,hy]

#print axioms base_meas
#print axioms point_meas
#print axioms window_open
#print axioms window_finite
#print axioms line_meas
#print axioms line_change
end NonLocalLib.Kernel.SliceLimit
