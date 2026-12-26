module

public import NonLocalLib.Application.P10TimePrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duality for signed integral operators on Lᵖ
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

namespace TimeFilter
variable {Ω : Set X} {T : ℝ} {g : X → ℝ}

def slow (T : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q]
    (a : ℕ → ℝ → Lp ℝ p μ) (v : ℝ → Lp ℝ p μ) :=
  ∀ z : ℝ → Lp ℝ q μ, MemLp z q (volume.restrict (Icc 0 T)) →
    Tendsto (fun n => ∫ s in Icc 0 T, pair μ p q (a n s) (z s)) atTop
      (𝓝 (∫ s in Icc 0 T, pair μ p q (v s) (z s)))

variable {a : ℕ → ℝ → Lp ℝ p μ} {v : ℝ → Lp ℝ p μ} {φ : ℝ → ℝ}

theorem localize (hv : IntegrableOn v (Icc 0 T) volume)
    (hφ : ContinuousOn φ (Icc 0 T)) (t : ℝ) (ht : t ∈ Icc 0 T) (z : Lp ℝ q μ) :
    (∫ s in Icc 0 T, pair μ p q (v s) ((Ici t).indicator (fun r => φ r • z) s)) =
      pair μ p q (future T φ v t) z := by
  have he (s : ℝ) : pair μ p q (v s) ((Ici t).indicator (fun r => φ r • z) s) =
      (Ici t).indicator (fun r => φ r • pair μ p q (v r) z) s := by
    by_cases hs : s ∈ Ici t
    · rw [indicator_of_mem hs,indicator_of_mem hs,map_smul]
    rw [indicator_of_notMem hs,indicator_of_notMem hs,map_zero]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  rw [show Ici t ∩ Icc 0 T = Icc t T by
        ext s; simp only [mem_inter_iff,mem_Ici,mem_Icc]; exact
          ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans h.1,h.2⟩⟩]
  exact (future_map hv hφ t ht ((pair μ p q).flip z)).symm

theorem weak_time (ha : ∀ n, ContinuousOn (a n) (Icc 0 T))
    (hv : IntegrableOn v (Icc 0 T) volume) (hw : slow T q a v)
    (hφ : ContinuousOn φ (Icc 0 T)) (t : ℝ) (ht : t ∈ Icc 0 T) (z : Lp ℝ q μ) :
    Tendsto (fun n => pair μ p q (future T φ (a n) t) z) atTop
      (𝓝 (pair μ p q (future T φ v t) z)) := by
  have hi (n) : IntegrableOn (a n) (Icc 0 T) volume :=
    (ha n).integrableOn_compact isCompact_Icc
  have hx := hw _ (time_test hφ t z)
  simp_rw [localize hv hφ t ht z,fun n => localize (hi n) hφ t ht z] at hx
  exact hx

#print axioms localize
#print axioms weak_time

end TimeFilter
end NonLocalLib.Application.P10.Periodic
