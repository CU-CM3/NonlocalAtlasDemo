module

public import NonLocalLib.Application.H4FifthEscape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The first exit of a continuous real path
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real ProbabilityTheory
namespace Stop
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω × ℝ → ℝ} {M s : ℝ}

def outside (M : ℝ) (f : ℝ → ℝ) := {r | 0 ≤ r ∧ f r ∉ Ioo 0 M}

def first (M : ℝ) (f : ℝ → ℝ) := sInf (outside M f)

variable {f : ℝ → ℝ}

theorem first_nonneg (M : ℝ) (f : ℝ → ℝ) : 0 ≤ first M f := by
  by_cases hh : (outside M f).Nonempty
  · exact le_csInf hh (fun _ h => h.1)
  rw [first,not_nonempty_iff_eq_empty.mp hh,Real.sInf_empty]

theorem outside_closed (hf : Continuous f) : IsClosed (outside M f) :=
  isClosed_Ici.inter (isOpen_Ioo.isClosed_compl.preimage hf)

theorem first_out (hf : Continuous f) (he : (outside M f).Nonempty) :
    first M f ∈ outside M f :=
  (outside_closed hf).csInf_mem he ⟨0,fun _ h => h.1⟩

theorem prior (hs : 0 ≤ s) (he : s < first M f) : f s ∈ Ioo 0 M := by
  by_contra hn
  exact he.not_ge (csInf_le (s:=outside M f) ⟨0,fun _ h => h.1⟩ ⟨hs,hn⟩)

theorem boundary (hf : Continuous f) (hx : f 0 ∈ Icc 0 M) (he : (outside M f).Nonempty) :
    f (first M f) = 0 ∨ f (first M f) = M := by
  have hm : f (first M f) ∈ Icc 0 M := by
    rcases (first_nonneg M f).eq_or_lt with h|h
    · rw [← h]
      exact hx
    have hs : Ico 0 (first M f) ⊆ f ⁻¹' Icc 0 M :=
      fun _ hn => Ioo_subset_Icc_self (prior hn.1 hn.2)
    have ht := closure_minimal hs (isClosed_Icc.preimage hf)
    rw [closure_Ico h.ne] at ht
    exact ht (right_mem_Icc.mpr h.le)
  have ht := (first_out hf he).2
  by_cases hi : f (first M f) = 0
  · exact Or.inl hi
  exact Or.inr (hm.2.eq_or_lt.resolve_right
    (fun hl => ht ⟨lt_of_le_of_ne hm.1 (Ne.symm hi),hl⟩))

theorem survives (hf : Continuous f) (he : (outside M f).Nonempty) (s : ℝ) :
    s < first M f ↔ ∀ r ∈ Icc 0 s, f r ∈ Ioo 0 M := by
  constructor
  · exact fun h _ hr => prior hr.1 (hr.2.trans_lt h)
  intro h
  by_contra hn
  exact (first_out hf he).2 (h _ ⟨first_nonneg _ _,le_of_not_gt hn⟩)

#print axioms boundary
#print axioms survives

end Stop

end NonLocalLib.Application.H4.Fifth
