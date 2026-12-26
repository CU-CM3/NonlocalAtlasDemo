module

public import NonLocalLib.Application.P10TimeProjection
public import NonLocalLib.Application.P10TimeStrong
public import NonLocalLib.Application.P10TimePerturb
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

theorem radius (Ω : Set X) (hg : Measurable g) (hi : Integrable g m) :
    Bound (m.restrict Ω) (conv g) ((∫ x, |g x| ∂m) + 1) :=
  convBound Ω hg hi (add_pos_of_nonneg_of_pos (integral_nonneg fun _ => abs_nonneg _) one_pos)
    (le_add_of_nonneg_right zero_le_one)

def spatial (Ω : Set X) [IsFiniteMeasure (m.restrict Ω)] (hg : Measurable g)
    (hi : Integrable g m) (hp : p ≠ ∞) := (radius Ω hg hi).op hp

theorem spatial_apply (hg : Measurable g) (hi : Integrable g m) (hp : p ≠ ∞) (v : V) :
    ⇑(spatial Ω hg hi hp v) =ᵐ[λΩ] fun x => ∫ y in Ω, g (x-y) * v y ∂m :=
  (radius Ω hg hi).op_apply hp v

theorem filtered (P : Cell X Y) (hΩ : MeasurableSet Ω)
    (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    (hg : Measurable g) (hi : Integrable g m) (hp : p ≠ ∞) (hq : q ≠ ∞)
    {a : ℕ → ℝ → V} {u : ℝ → U} {L : ℝ}
    (ha : ∀ n, ContinuousOn (a n) (Icc 0 T))
    (hb : ∀ n t, t ∈ Icc 0 T → ‖a n t‖ ≤ L) (hu : MemLp u p τ)
    (hw : periodicLimit ν P T ε q a u) :
    (∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 T) →
      Tendsto (fun n => ∫ t in Icc 0 T, ‖future T φ (fun s => spatial Ω hg hi hp (a n s)) t -
        future T φ (fun s => spatial Ω hg hi hp (mean ν λΩ hp (u s))) t‖ ^ p.toReal)
        atTop (𝓝 0)) ∧
    periodicLimit ν P T ε q (fun n t => spatial Ω hg hi hp (a n t))
      (fun t => uniformField ν λΩ (spatial Ω hg hi hp (mean ν λΩ hp (u t)))) := by
  have hslow := hw.slow_mean hp
  have hv := (hu.continuousLinearMap_comp (mean ν λΩ hp)).integrable (Fact.out : 1 ≤ p)
  constructor
  · intro φ hφ
    exact strong_time hg hi (radius Ω hg hi) hp ha hb hv hslow hφ
  intro z hz
  simp_rw [uniform_pair]
  exact filtered_time ν P hΩ he hε (radius Ω hg hi) hp hq ha hb hslow z hz

#print axioms filtered

end TimeFilter
end NonLocalLib.Application.P10.Periodic
