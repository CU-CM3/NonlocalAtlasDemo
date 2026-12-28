module

public import NonLocalLib.Application.H4FifthExitTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Measurability of the first exit and finite history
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

def history (X : Ω × ℝ → ℝ) (hc : ∀ ω, Continuous (fun r => X (ω,r)))
    (s : ℝ) (ω : Ω) : C(Icc 0 s,ℝ) :=
  ⟨fun r => X (ω,r.val),(hc ω).comp continuous_subtypeVal⟩

def stays (M s : ℝ) := {p : C(Icc 0 s,ℝ) | range p ⊆ Ioo 0 M}

def time (M : ℝ) (X : Ω × ℝ → ℝ) (ω : Ω) := first M (fun r => X (ω,r))

theorem stays_open (M s : ℝ) : IsOpen (stays M s) :=
  ContinuousMap.isOpen_setOfPred_range_subset isOpen_Ioo

theorem history_meas (hx : Measurable X) (hc : ∀ ω, Continuous (fun r => X (ω,r))) (s : ℝ) :
    Measurable (history X hc s) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  exact hx.comp (measurable_id.prodMk measurable_const)

omit [MeasurableSpace Ω] in
theorem history_mem (hc : ∀ ω, Continuous (fun r => X (ω,r))) (s M : ℝ) (ω : Ω) :
    history X hc s ω ∈ stays M s ↔ ∀ r ∈ Icc 0 s, X (ω,r) ∈ Ioo 0 M := by
  constructor
  · intro h r hr
    exact h ⟨⟨r,hr⟩,rfl⟩
  intro h y hy
  obtain ⟨z,rfl⟩ := hy
  exact h z.val z.property

theorem ever_meas (hx : Measurable X) (hc : ∀ ω, Continuous (fun r => X (ω,r)))
    (M : ℝ) :
    MeasurableSet {ω | (outside M (fun r => X (ω,r))).Nonempty} := by
  have he : {ω | (outside M (fun r => X (ω,r))).Nonempty} =
      ⋃ n : ℕ, (history X hc n ⁻¹' stays M n)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,mem_compl_iff,mem_preimage,history_mem]
    constructor
    · rintro ⟨r,hr,hx⟩
      obtain ⟨n,hn⟩ := exists_nat_ge r
      exact ⟨n,fun h => hx (h r ⟨hr,hn⟩)⟩
    rintro ⟨n,hn⟩
    push Not at hn
    obtain ⟨r,hr,h⟩ := hn
    exact ⟨r,hr.1,h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun n =>
    ((stays_open _ _).measurableSet.preimage (history_meas hx hc _)).compl)

theorem time_meas (hx : Measurable X) (hc : ∀ ω, Continuous (fun r => X (ω,r))) (M : ℝ) :
    Measurable (time M X) := by
  apply measurable_of_Ioi
  intro s
  by_cases hs : 0 ≤ s
  · have he : time M X ⁻¹' Ioi s =
        {ω | (outside M (fun r => X (ω,r))).Nonempty} ∩ (history X hc s ⁻¹' stays M s) := by
      ext ω
      simp only [mem_preimage,mem_Ioi,mem_inter_iff,mem_ofPred_eq,history_mem,time]
      by_cases hn : (outside M (fun r => X (ω,r))).Nonempty
      · rw [survives (hc ω) hn,and_iff_right hn]
      rw [first,not_nonempty_iff_eq_empty.mp hn,Real.sInf_empty]
      simp [not_lt.mpr hs]
    rw [he]
    exact (ever_meas hx hc _).inter
      ((stays_open _ _).measurableSet.preimage (history_meas hx hc _))
  have he : time M X ⁻¹' Ioi s = univ :=
    eq_univ_of_forall (fun ω => (lt_of_not_ge hs).trans_le (first_nonneg _ _))
  rw [he]
  exact MeasurableSet.univ

#print axioms time_meas

end Stop

end NonLocalLib.Application.H4.Fifth
