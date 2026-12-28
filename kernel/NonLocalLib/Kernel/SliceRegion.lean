module

public import NonLocalLib.Kernel.SliceMeasure
public import NonLocalLib.Kernel.SliceFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Physical-domain integration over the genuine sections of a body -/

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

def sectionSum (U : Set (Body d)) (e : ι → Body d) (F : ι × Body d → ℝ≥0∞)
    (p : ι × Body d) := ∫⁻ t in windowSet U e p, F (p.1,point e p t)

variable {F : ι × Body d → ℝ≥0∞}

omit [MeasurableSpace ι] in
theorem section_indicator (hU : IsOpen U) :
    sectionSum U e F = lineSum e ((Prod.snd ⁻¹' U).indicator F) := by
  ext p
  rw [sectionSum,lineSum,← lintegral_indicator (window_open hU e p).measurableSet]
  apply lintegral_congr
  intro t
  by_cases ht : point e p t ∈ U
  · rw [Set.indicator_of_mem (show t ∈ windowSet U e p from ht),
      Set.indicator_of_mem (show (p.1,point e p t) ∈ Prod.snd ⁻¹' U from ht)]
  · rw [Set.indicator_of_notMem (show t ∉ windowSet U e p from ht),
      Set.indicator_of_notMem (show (p.1,point e p t) ∉ Prod.snd ⁻¹' U from ht)]

theorem section_meas (he : Measurable e) (hU : IsOpen U) (hf : Measurable F) :
    Measurable (sectionSum U e F) := by
  rw [section_indicator hU]
  exact line_meas he (hf.indicator (hU.measurableSet.preimage measurable_snd))

theorem section_change (he : Measurable e) (h : ∀ i, ‖e i‖ = 1)
    (hU : IsOpen U) (hf : Measurable F) :
    (∫⁻ p, sectionSum U e F p ∂lineMeasure μ e) = ∫⁻ i, (∫⁻ x in U, F (i,x)) ∂μ := by
  have hm := hf.indicator (hU.measurableSet.preimage measurable_snd)
  rw [section_indicator hU,line_change he h hm,lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro i
  rw [← lintegral_indicator hU.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U <;> simp [Set.indicator,Set.mem_preimage,hx]

theorem section_vanish (he : Measurable e) (h : ∀ i, ‖e i‖ = 1)
    (hU : IsOpen U) (hf : Measurable F)
    (h₀ : ∀ i, ∀ᵐ x ∂volume.restrict U, F (i,x) = 0) :
    ∀ᵐ p ∂lineMeasure μ e, ∀ᵐ t ∂volume.restrict (windowSet U e p),
      F (p.1,point e p t) = 0 := by
  have hz : (∫⁻ p, sectionSum U e F p ∂lineMeasure μ e) = 0 := by
    rw [section_change he h hU hf]
    simp_rw [fun i => lintegral_congr_ae (h₀ i),lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff (section_meas he hU hf)).mp hz] with p hp
  have hm : Measurable (fun t => F (p.1,point e p t)) :=
    hf.comp (measurable_const.prodMk (show Continuous (point e p) by unfold point; fun_prop).measurable)
  exact (lintegral_eq_zero_iff hm).mp hp

#print axioms section_indicator
#print axioms section_meas
#print axioms section_change
#print axioms section_vanish
end NonLocalLib.Kernel.SliceLimit
