module

public import NonLocalLib.Application.G8BarrierCenters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reindex one vertex against a fresh independent draw
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {n : ℕ} {S : Set E} {t b : ℝ}

variable [MetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    {r A : ℝ} {d : ℕ}

omit [MeasurableSpace E] [MeasurableSpace X] [BorelSpace E] [SecondCountableTopology E]
    [MetricSpace E] in
theorem swap_hits (z : ℕ → E) {i : ℕ} (hi : i < n) (S : Set E) :
    hits z n S ≤ 1 + hits (z ∘ Equiv.swap i n) n S := by
  let a := S.indicator (fun _ => (1:ℝ))
  let s := Finset.range n
  have hi' : i ∈ s := Finset.mem_range.mpr hi
  have he : (∑ j ∈ s.erase i, a (z j)) =
      ∑ j ∈ s.erase i, a (z (Equiv.swap i n j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
    rw [Equiv.swap_apply_of_ne_of_ne hji (Finset.mem_range.mp hj').ne]
  have ha : a (z i) ≤ 1 := by
    by_cases h : z i ∈ S <;> simp [a,h]
  have hb : 0 ≤ a (z (Equiv.swap i n i)) := indicator_nonneg (fun _ _ => zero_le_one) _
  change (∑ j ∈ s, a (z j)) ≤ 1 + ∑ j ∈ s, a (z (Equiv.swap i n j))
  rw [← Finset.add_sum_erase s _ hi',← Finset.add_sum_erase s
    (fun j => a (z (Equiv.swap i n j))) hi',he]
  linarith only [ha,hb]

omit [IsProbabilityMeasure μ] in
theorem any_center (h : Sample P μ Z) {i : ℕ} (hi : i < n) (r b : ℝ) (ht : 0 ≤ t)
    (ha : ∀ Y : ℕ → X → E, Sample P μ Y → ∀ x : E,
      P.real {ω | b ≤ hits (fun j => Y j ω) n (closedBall x r)} ≤ t) :
    P.real {ω | 1+b ≤ hits (fun j => Z j ω) n (closedBall (Z i ω) r)} ≤ t := by
  let Y := fun j => Z (Equiv.swap i n j)
  have hh : Sample P μ Y :=
    ⟨fun j => h.laws _, h.independent.precomp (Equiv.swap i n).injective⟩
  apply le_trans _ (centers hh n r b ht (ha Y hh))
  refine measureReal_mono ?_
  intro ω hω
  have hz : Y n = Z i := by simp [Y]
  simp only [mem_ofPred_eq,hz] at hω ⊢
  exact le_of_add_le_add_left (hω.trans (swap_hits _ hi _))

end NonLocalLib.Application.G8.Barrier
