module

public import NonLocalLib.Application.P10TimePeriodic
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

variable [m.IsNegInvariant] [IsFiniteMeasure (m.restrict Ω)]
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
local notation "λΩ" => m.restrict Ω
local notation "V" => Lp ℝ p λΩ
local notation "U" => Lp ℝ p (Measure.prod λΩ ν)
local notation "τ" => volume.restrict (Icc 0 T)

-- claim: P10-t2-10@1
/-- Theorem 2.10 on the entire sequence. A vector field is a finite family
of components. Strong convergence is expressed with the sum of the p-th
powers of their space-time norms. The unit cell has Haar probability.
For t and s in [0,T] the time cutoff is exactly t ≤ s, as in future.
Use spatial_apply and mean_coe to read off each iterated integral. -/
theorem convolution_limits (P : Cell X Y) (hΩ : MeasurableSet Ω)
    (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    (hg : Measurable g) (hi : Integrable g m) (hp : p ≠ ∞) (hq : q ≠ ∞)
    {d : ℕ} {a : Fin d → ℕ → ℝ → V} {u : Fin d → ℝ → U} {L : ℝ}
    (ha : ∀ i n, ContinuousOn (a i n) (Icc 0 T))
    (hb : ∀ i n t, t ∈ Icc 0 T → ‖a i n t‖ ≤ L) (hu : ∀ i, MemLp (u i) p τ)
    (hw : ∀ i, periodicLimit ν P T ε q (a i) (u i)) :
    (∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 T) →
      Tendsto (fun n => ∑ i : Fin d, ∫ t in Icc 0 T,
        ‖future T φ (fun s => spatial Ω hg hi hp (a i n s)) t -
          future T φ (fun s => spatial Ω hg hi hp (mean ν λΩ hp (u i s))) t‖ ^ p.toReal)
        atTop (𝓝 0)) ∧
    (∀ i, periodicLimit ν P T ε q (fun n t => spatial Ω hg hi hp (a i n t))
      (fun t => uniformField ν λΩ (spatial Ω hg hi hp (mean ν λΩ hp (u i t))))) := by
  have h (i) := filtered ν P hΩ he hε hg hi hp hq (ha i) (hb i) (hu i) (hw i)
  refine ⟨?_,fun i => (h i).2⟩
  intro φ hφ
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => (h i).1 φ hφ)

#print axioms convolution_limits

end TimeFilter
end NonLocalLib.Application.P10.Periodic
