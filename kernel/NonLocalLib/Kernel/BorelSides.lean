module
public import NonLocalLib.Kernel.RationalSides
public import NonLocalLib.Kernel.SectionNull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurability of a genuine gap between one-sided essential values
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide leftSide_ne rightSide_ne jumps)
variable {w f g : ℝ → ℝ} {t l r : ℝ} {P : ℝ → Prop}

variable {X : Type*} [MeasurableSpace X] {a : X → ℝ} {V : X → ℝ → ℝ}

theorem ae_section_set {Q : X → ℝ → Prop}
    (h : MeasurableSet {p : X × ℝ | Q p.1 p.2}) :
    MeasurableSet {x : X | ∀ᵐ t ∂volume, Q x t} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) h.compl)
    measurable_const

theorem exists_section_set {Q : X → ℚ → Prop} (h : ∀ i, MeasurableSet {x | Q x i}) :
    MeasurableSet {x | ∃ i, Q x i} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h

theorem section_and {P Q : X → Prop}
    (hp : MeasurableSet {x | P x}) (hq : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x ∧ Q x} := hp.inter hq

theorem rising_set (ha : Measurable a)
    (hv : Measurable (fun p : X × ℝ => V p.1 p.2)) :
    MeasurableSet {x : X | rising (V x) (a x)} := by
  unfold rising
  apply exists_section_set
  intro b
  apply exists_section_set
  intro c
  refine section_and (MeasurableSet.const ((b:ℝ) < c)) (section_and ?_ ?_)
  · simp only [left_detect]
    apply exists_section_set
    intro i
    refine section_and (measurableSet_lt measurable_const ha) (ae_section_set ?_)
    exact ((measurableSet_lt (measurable_const (a:=(i:ℝ))) measurable_snd).inter
      (measurableSet_lt measurable_snd (ha.comp measurable_fst))).imp
        (measurableSet_lt hv measurable_const)
  simp only [right_detect]
  apply exists_section_set
  intro i
  refine section_and (measurableSet_lt ha measurable_const) (ae_section_set ?_)
  exact ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const (a:=(i:ℝ))))).imp
      (measurableSet_lt measurable_const hv)

theorem separated_set (ha : Measurable a)
    (hv : Measurable (fun p : X × ℝ => V p.1 p.2)) :
    MeasurableSet {x : X | separated (V x) (a x)} :=
  (rising_set ha hv).union (rising_set (V:=fun x u => -V x u) ha hv.neg)

#print axioms ae_section_set
#print axioms exists_section_set
#print axioms section_and
#print axioms rising_set
#print axioms separated_set

end NonLocalLib.Kernel.Slicing
