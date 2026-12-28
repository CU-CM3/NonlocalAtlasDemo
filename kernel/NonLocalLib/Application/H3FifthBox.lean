module

public import NonLocalLib.Application.H3FifthOrthant

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Small boxes with no coordinate threshold at zero
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Renewal
variable {a b d e y : I → ℝ}


def OffZero (a : I → ℝ) := ∀ i, a i ≠ 0

theorem OffZero.inf (ha : OffZero a) (hb : OffZero b) : OffZero (a ⊓ b) := by
  intro i
  change min (a i) (b i) ≠ 0
  rcases le_total (a i) (b i) with h|h
  · rw [min_eq_left h]; exact ha i
  rw [min_eq_right h]; exact hb i

theorem OffZero.sup (ha : OffZero a) (hb : OffZero b) : OffZero (a ⊔ b) := by
  intro i
  change max (a i) (b i) ≠ 0
  rcases le_total (a i) (b i) with h|h
  · rw [max_eq_right h]; exact hb i
  rw [max_eq_left h]; exact ha i

def cuts (I : Type*) := {s : Set (I → ℝ) | ∃ b : I → ℝ, OffZero b ∧ s = Iic b}

theorem cut_pi (I : Type*) : IsPiSystem (cuts I) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _
  exact ⟨_,ha.inf hb,Iic_inter_Iic⟩

def box (a b : I → ℝ) := {x : I → ℝ | ∀ i, x i ∈ Ioc (a i) (b i)}

def boxes (I : Type*) := {s : Set (I → ℝ) | ∃ a b, OffZero a ∧ OffZero b ∧ s = box a b}

theorem box_pi (I : Type*) : IsPiSystem (boxes I) := by
  rintro _ ⟨a,b,ha,hb,rfl⟩ _ ⟨d,e,hd,he,rfl⟩ _
  refine ⟨_,_,ha.sup hd,hb.inf he,?_⟩
  ext x
  simp only [box,mem_inter_iff,mem_ofPred_eq,mem_Ioc,Pi.sup_apply,Pi.inf_apply,
    sup_lt_iff,le_inf_iff,forall_and]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem nz_between (h : u < v) : ∃ w : ℝ, w ≠ 0 ∧ u < w ∧ w < v := by
  obtain ⟨w,h₁,h₂⟩ := exists_between h
  by_cases hw : w = 0
  · obtain ⟨z,hz,hz'⟩ := exists_between h₂
    exact ⟨z,hw ▸ hz.ne',h₁.trans hz,hz'⟩
  exact ⟨w,hw,h₁,h₂⟩

variable [Fintype I]

theorem cut_measurable : ∀ s ∈ cuts I, MeasurableSet s := by
  rintro _ ⟨b,_,rfl⟩
  exact measurableSet_Iic

theorem box_measurable : ∀ s ∈ boxes I, MeasurableSet s := by
  rintro _ ⟨a,b,_,_,rfl⟩
  rw [box,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioc

theorem small_boxes (U : Set (I → ℝ)) (hU : IsOpen U) (x : I → ℝ) (hx : x ∈ U) :
    ∃ s ∈ boxes I, s ∈ 𝓝 x ∧ s ⊆ U := by
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp hU x hx
  choose a ha ha' ha'' using fun i => nz_between (sub_lt_self (x i) hδ)
  choose b hb hb' hb'' using fun i => nz_between (lt_add_of_pos_right (x i) hδ)
  refine ⟨box a b,⟨a,b,ha,hb,rfl⟩,?_,?_⟩
  · rw [box,Set.ofPred_forall,iInter_mem]
    intro i
    exact (continuous_apply i).continuousAt (Ioc_mem_nhds (ha'' i) (hb' i))
  intro y hy
  apply hs
  rw [Metric.mem_ball,dist_pi_lt_iff hδ]
  intro i
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(hy i).1,(hy i).2,ha' i,hb'' i]

#print axioms small_boxes

end Renewal

end NonLocalLib.Application.H3Fifth
