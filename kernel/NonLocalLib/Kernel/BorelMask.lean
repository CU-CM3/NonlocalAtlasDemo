module
public import NonLocalLib.Kernel.InteriorMask
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borel localization generated from compactly supported interior tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D A B : Set E} {u v : E → ℝ}

variable [FiniteDimensional ℝ E]

theorem mask_iUnion (ho : IsOpen D) (s : ℕ → Set E)
    (h : ∀ i, Interior D (window D (s i))) : Interior D (window D (⋃ i, s i)) := by
  apply Interior.limit _ (fun n => window D (accumulate s n))
  · intro n
    induction n with
    | zero =>
      have he : accumulate s 0 = s 0 := by ext x; simp
      rw [he]
      exact h 0
    | succ n ih =>
      rw [accumulate_succ]
      exact mask_union ho ih (h (n+1))
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ (⋃ i, s i)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    filter_upwards [eventually_ge_atTop i] with n hn
    have hz : x ∈ accumulate s n := mem_accumulate.mpr ⟨_,hn,hi⟩
    by_cases hd : x ∈ D
    · rw [window_eq _ _ hd,window_eq _ _ hd,indicator_of_mem hx,indicator_of_mem hz]
    simp [window,hd]
  filter_upwards with n
  have hz : x ∉ accumulate s n := by
    intro hz
    obtain ⟨i,_,hi⟩ := mem_accumulate.mp hz
    exact hx (mem_iUnion.mpr ⟨i,hi⟩)
  rw [window,window,indicator_of_notMem (show x ∉ D ∩ ⋃ i, s i from fun h => hx h.2),
    indicator_of_notMem (show x ∉ D ∩ accumulate s n from fun h => hz h.2)]

variable [m : MeasurableSpace E] [BorelSpace E]

theorem mask_borel (ho : IsOpen D) (ha : MeasurableSet A) : Interior D (window D A) := by
  have he : m = borel E := BorelSpace.measurable_eq
  rw [he] at ha
  change MeasurableSpace.GenerateMeasurable {B : Set E | IsOpen B} A at ha
  induction ha with
  | basic B h => exact mask_open ho h
  | empty => exact mask_open ho isOpen_empty
  | compl _ _ ih => exact mask_compl ho ih
  | iUnion s _ ih => exact mask_iUnion ho s ih

#print axioms mask_iUnion
#print axioms mask_borel

end NonLocalLib.Kernel.Slicing
