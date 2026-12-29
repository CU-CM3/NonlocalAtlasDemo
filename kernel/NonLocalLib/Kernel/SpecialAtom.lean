module
public import NonLocalLib.Kernel.OpenLineParts
public import NonLocalLib.Kernel.PrimitiveJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The atoms and their signs are determined by actual one-sided essential limits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {t : ℝ}

def atomValue (S : Set ℝ) (g : ℝ → ℝ) (t : ℝ) := S.indicator g t

theorem SpecialLine.local_rep (h : SpecialLine U S w f g) (ht : t ∈ U) :
    ∃ a b : ℝ, t ∈ Ioo a b ∧ represented w f (Measure.count.restrict S) g a b := by
  obtain ⟨c,hc⟩ := h.primitive t ht
  obtain ⟨V,hv,hx,hp⟩ := local_full_patch hc
  obtain ⟨a,b,ha,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.mem_nhds hx)
  refine ⟨a,b,ha,c,(ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  exact hp.mono fun _ hh ht => hh (hb ht)

theorem count_value (S : Set ℝ) (g : ℝ → ℝ) (t : ℝ) :
    (Measure.count.restrict S).real {t} * g t = atomValue S g t := by
  rw [measureReal_def,Measure.restrict_apply (measurableSet_singleton _),atomValue]
  by_cases ht : t ∈ S
  · rw [singleton_inter_of_mem ht,Measure.count_singleton,ENNReal.toReal_one,one_mul,
      indicator_of_mem ht]
  rw [singleton_inter_of_notMem ht,measure_empty,ENNReal.toReal_zero,zero_mul,
    indicator_of_notMem ht]

theorem SpecialLine.traces (h : SpecialLine U S w f g) (ht : t ∈ U) :
    ∃ l : ℝ, Tendsto w (leftSide t) (𝓝 l) ∧
      Tendsto w (rightSide t) (𝓝 (l + atomValue S g t)) := by
  obtain ⟨a,b,ha,hb⟩ := h.local_rep ht
  rw [← count_value]
  exact primitive_traces h.volume h.surface hb ha

theorem SpecialLine.atom_iff (h : SpecialLine U S w f g) :
    t ∈ jumps U w ↔ atomValue S g t ≠ 0 := by
  by_cases ht : t ∈ U
  · obtain ⟨a,b,ha,hb⟩ := h.local_rep ht
    rw [← count_value]
    exact primitive_jump h.volume h.surface hb ha ht
  rw [atomValue,indicator_of_notMem (show t ∉ S from fun hh => ht (h.inside hh))]
  exact iff_of_false (fun hh => ht hh.1) (fun hh => hh rfl)

theorem SpecialLine.value (h : SpecialLine U S w f g) (ht : t ∈ U)
    {l r : ℝ} (hl : Tendsto w (leftSide t) (𝓝 l)) (hr : Tendsto w (rightSide t) (𝓝 r)) :
    atomValue S g t = r - l := by
  obtain ⟨c,hc,hd⟩ := h.traces ht
  have := leftSide_ne t
  have := rightSide_ne t
  rw [tendsto_nhds_unique hl hc,tendsto_nhds_unique hr hd,add_sub_cancel_left]

#print axioms SpecialLine.local_rep
#print axioms count_value
#print axioms SpecialLine.traces
#print axioms SpecialLine.atom_iff
#print axioms SpecialLine.value

end NonLocalLib.Kernel.Slicing
