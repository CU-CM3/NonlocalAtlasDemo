module

public import NonLocalLib.Application.H3FifthBox

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Closed-orthant criterion for convergence of finite-dimensional laws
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


variable [Fintype I]

theorem box_sdiff (ha : OffZero a) (hb : OffZero b) :
    ∃ T : Finset (Set (I → ℝ)), (∀ s ∈ T, s ∈ cuts I) ∧
      (⋃ s ∈ T, s) ⊆ Iic b ∧ box a b = Iic b \ (⋃ s ∈ T, s) := by
  classical
  let f (i : I) (j : I) := if j = i then min (a i) (b i) else b j
  let T : Finset (Set (I → ℝ)) := Finset.univ.image (fun i => Iic (f i))
  have he (y : I → ℝ) : y ∈ ⋃ s ∈ T, s ↔ ∃ i, y ≤ f i := by
    simp [T]
  have hle (i : I) : f i ≤ b := by
    intro j
    by_cases hj : j = i
    · subst j; simp [f]
    simp [f,hj]
  refine ⟨T,?_,?_,?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨f i,?_,rfl⟩
    intro j
    by_cases hj : j = i
    · subst j; simp only [f,ite_eq_left rfl]; exact ha.inf hb i
    simpa only [f,ite_eq_right hj] using hb j
  · intro y hy
    obtain ⟨i,hi⟩ := (he y).mp hy
    exact hi.trans (hle i)
  ext y
  rw [Set.mem_sdiff,mem_Iic,he]
  constructor
  · intro h
    refine ⟨fun i => (h i).2,?_⟩
    rintro ⟨i,hi⟩
    have h' := hi i
    simp only [f,ite_eq_left rfl,le_min_iff] at h'
    exact (h i).1.not_ge h'.1
  rintro ⟨hy,hn⟩ i
  refine ⟨?_,hy i⟩
  by_contra! hi
  apply hn
  refine ⟨i,?_⟩
  intro j
  by_cases hj : j = i
  · subst j; simpa [f] using And.intro hi (hy i)
  simpa [f,hj] using hy j

theorem orthant_criterion {μ : ℝ → ProbabilityMeasure (I → ℝ)} {ν : ProbabilityMeasure (I → ℝ)}
    (h : ∀ a, OffZero a → Tendsto (fun c => (μ c : Measure (I → ℝ)) (Iic a)) atTop
      (𝓝 ((ν : Measure (I → ℝ)) (Iic a)))) : Tendsto μ atTop (𝓝 ν) := by
  have hc : ∀ s ∈ cuts I, Tendsto (fun c => (μ c : Measure (I → ℝ)).real s) atTop
      (𝓝 ((ν : Measure (I → ℝ)).real s)) := by
    rintro _ ⟨b,hb,rfl⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h b hb)
  apply (box_pi I).tendsto_probabilityMeasure_of_tendsto_of_mem box_measurable small_boxes
  rintro _ ⟨a,b,ha,hb,rfl⟩
  obtain ⟨T,hT,hsub,he⟩ := box_sdiff ha hb
  have hu : MeasurableSet (⋃ s ∈ T, s) :=
    MeasurableSet.biUnion (Finset.countable_toSet T) fun s hs => cut_measurable s (hT s hs)
  have hh := (hc _ ⟨_,hb,rfl⟩).sub
    ((cut_pi I).tendsto_measureReal_biUnion hT cut_measurable hc)
  rw [he]
  have hdiff (m : ProbabilityMeasure (I → ℝ)) :
      (m : Measure (I → ℝ)).real (Iic b) - (m : Measure (I → ℝ)).real (⋃ s ∈ T, s)
        = (m : Measure (I → ℝ)).real (Iic b \ (⋃ s ∈ T, s)) :=
    (measureReal_sdiff hsub hu (measure_ne_top _ _)).symm
  simp_rw [hdiff] at hh
  simpa using hh

#print axioms orthant_criterion

end Renewal

end NonLocalLib.Application.H3Fifth
