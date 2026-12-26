module

public import NonLocalLib.Application.P10TimeMean
public import NonLocalLib.Application.P10TimeWeak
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

open Coeff
variable {J : Type*} [MetricSpace J] [CompactSpace J] [SecondCountableTopology J]
    [MeasurableSpace J] [BorelSpace J] (ν : Measure J) [IsProbabilityMeasure ν]
    [IsFiniteMeasure μ]
local notation "V" => Lp ℝ p μ
local notation "U" => Lp ℝ p (μ.prod ν)

theorem slow_pair (hp : p ≠ ∞) (u : U) (z : Lp ℝ q μ) :
    cellPair ν μ p q u (lift q μ J z) = pair μ p q (mean ν μ hp u) z := by
  rw [cellPair_eq,pair_eq]
  apply integral_congr_ae
  filter_upwards [(constant μ J).coe z,mean_coe ν hp u] with x hx hu
  change lift q μ J z x = ContinuousMap.const J (z x) at hx
  rw [hu,hx,← integral_mul_const]
  rfl

def uniformField (μ : Measure S) : Lp ℝ p μ →L[ℝ] Lp ℝ p (μ.prod ν) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst).toContinuousLinearMap

theorem uniform_pair (u : V) (z : Lp C(J,ℝ) q μ) :
    cellPair ν μ p q (uniformField ν μ u) z = pair μ p q u (avg μ ν z) := by
  rw [cellPair_eq,pair_eq]
  apply integral_congr_ae
  have he : ⇑(uniformField ν μ u) =ᵐ[μ.prod ν] (fun w => u w.1) :=
    Lp.coeFn_compMeasurePreserving u (measurePreserving_fst (ν := ν))
  filter_upwards [Measure.ae_ae_of_ae_prod he,avg_coe ν z] with x hx hz
  rw [hz,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  exact congrArg (· * z x y) hy

section Time
variable {ν₀ : Measure Y} [IsProbabilityMeasure ν₀]
    [IsFiniteMeasure (m.restrict Ω)]

def periodicLimit (ν : Measure Y) [IsProbabilityMeasure ν] (P : Cell X Y)
    (T : ℝ) (ε : ℕ → ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q]
    (a : ℕ → ℝ → Lp ℝ p (m.restrict Ω)) (u : ℝ → Lp ℝ p ((m.restrict Ω).prod ν)) :=
  ∀ z : ℝ → Lp C(Y,ℝ) q (m.restrict Ω), MemLp z q (volume.restrict (Icc 0 T)) →
    Tendsto (fun n => ∫ s in Icc 0 T, pair (m.restrict Ω) p q (a n s)
      (reconstruct (m.restrict Ω) P (ε n) (z s))) atTop
      (𝓝 (∫ s in Icc 0 T, cellPair ν (m.restrict Ω) p q (u s) (z s)))

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y] in
theorem periodicLimit.slow_mean (hp : p ≠ ∞) {P : Cell X Y}
    {a : ℕ → ℝ → Lp ℝ p (m.restrict Ω)} {u : ℝ → Lp ℝ p ((m.restrict Ω).prod ν₀)}
    (h : periodicLimit ν₀ P T ε q a u) :
    slow T q a (fun t => mean ν₀ (m.restrict Ω) hp (u t)) := by
  intro z hz
  have ht := h _ (hz.continuousLinearMap_comp (lift q (m.restrict Ω) Y))
  simp_rw [lift_id,slow_pair ν₀ hp] at ht
  exact ht
end Time

end TimeFilter
end NonLocalLib.Application.P10.Periodic
