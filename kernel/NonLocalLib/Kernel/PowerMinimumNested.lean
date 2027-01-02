module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumLevels
public import NonLocalLib.Kernel.PowerMinimumClose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Closed nested convex sets in real Lp have a common point when bounded
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [Fact (1 ≤ ENNReal.ofReal p)]


theorem nested (hp : 1 < p) {B : ℝ} (hB : 0 ≤ B)
    (S : ℕ → Set (Values μ p)) (hne : ∀ n, (S n).Nonempty)
    (hb : ∀ n, ∀ x ∈ S n, ‖x‖^p ≤ B)
    (hm : Antitone S) (hc : ∀ n, Convex ℝ (S n)) (hcl : ∀ n, IsClosed (S n)) :
    ∃ x, ∀ n, x ∈ S n := by
  obtain ⟨α,h₁,h₂⟩ := levels (fun x => ‖x‖^p)
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) S hne hb
  choose f hf hg using h₁
  have hC : CauchySeq f := by
    refine Metric.cauchySeq_iff'.mpr fun r hr => ?_
    obtain ⟨δ,hδ,h⟩ := close μ hp hB hr
    obtain ⟨m,hmin⟩ := h₂ δ hδ
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((step_small hδ).and (eventually_ge_atTop m))
    refine ⟨N,fun k hk => h _ _ (hb k _ (hf k)) ?_⟩
    have hmid : center (f k) (f N) ∈ S m :=
      hc m (hm (hN k hk).2 (hf k)) (hm (hN N le_rfl).2 (hf N))
        (by norm_num) (by norm_num) (by norm_num)
    linarith only [hmin _ hmid,hg k,hg N,(hN k hk).1,(hN N le_rfl).1]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x,fun n => (hcl n).mem_of_tendsto hx ?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  exact hm hk (hf k)

end NonLocalLib.Kernel.PowerMinimum
