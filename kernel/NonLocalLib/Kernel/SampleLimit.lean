module

public import NonLocalLib.Kernel.UnitFactors
public import NonLocalLib.Kernel.CellRecovery
public import NonLocalLib.Kernel.CellConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Two-sided transfer of continuum energy limits to finite point clouds -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology CellAverage

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {η : ℝ → ℝ} {d p : ℕ} {ε : ℕ → ℝ}

/-- One outcome suffices. No probability statement on the sample space
is part of these deterministic hypotheses. -/
structure Sampling (μ : Measure X) (ν : ℕ → Measure X) (ε : ℕ → ℝ) where
  pos : ∀ n, 0 < ε n
  small : Tendsto ε atTop (𝓝 0)
  move : ℕ → X → X
  points : ℕ → Finset X
  finite : ∀ n x, move n x ∈ points n
  push : ∀ n, MeasurePreserving (move n) μ (ν n)
  offset : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ offset n
  bound : ∀ n, ∀ᵐ x ∂μ, dist x (move n x) ≤ offset n
  rate : Tendsto (fun n => offset n / ε n) atTop (𝓝 0)

structure LocalLimit (μ : Measure X) (η : ℝ → ℝ) (d p : ℕ) (G : (X → ℝ) → ℝ≥0∞) : Prop where
  below : ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    ∀ (u : X → ℝ) (v : ℕ → X → ℝ), MemLp u p μ → (∀ n, MemLp (v n) p μ) →
    Tendsto (fun n => error μ p (v n) u) atTop (𝓝 0) →
    G u ≤ liminf (fun n => ENNReal.ofReal (energy η μ d p (r n) (v n))) atTop
  recover : ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    ∀ u : X → ℝ, MemLp u p μ → ∃ v : ℕ → X → ℝ, (∀ n, MemLp (v n) p μ) ∧
      Tendsto (fun n => error μ p (v n) u) atTop (𝓝 0) ∧
      limsup (fun n => ENNReal.ofReal (energy η μ d p (r n) (v n))) atTop ≤ G u

/-- Sequential Γ-limit along the maps, with a lower bound also on
each selected subsequence. F can include a degree transform. -/
structure SampleLimit (p : ℕ) (S : Sampling μ ν ε)
    (F : ℕ → (X → ℝ) → ℝ) (G : (X → ℝ) → ℝ≥0∞) : Prop where
  below : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (u : X → ℝ) (v : ℕ → X → ℝ),
    MemLp u p μ → (∀ n, MemLp (v n) p (ν (φ n))) →
    Tendsto (fun n => error μ p (v n ∘ S.move (φ n)) u) atTop (𝓝 0) →
    G u ≤ liminf (fun n => ENNReal.ofReal (F (φ n) (v n))) atTop
  recover : ∀ u : X → ℝ, MemLp u p μ → ∃ v : ℕ → X → ℝ,
      (∀ n, MemLp (v n) p (ν n)) ∧
      Tendsto (fun n => error μ p (v n ∘ S.move n) u) atTop (𝓝 0) ∧
      limsup (fun n => ENNReal.ofReal (F n (v n))) atTop ≤ G u

omit [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (ν n)] [SecondCountableTopology X]
    [BorelSpace X] in
theorem Sampling.stagnates (S : Sampling μ ν ε) :
    ∀ᵐ x ∂μ, Tendsto (fun n => S.move n x) atTop (𝓝 x) := by
  have hz : Tendsto S.offset atTop (𝓝 0) := by
    have h := S.rate.mul S.small
    rw [mul_zero] at h
    exact h.congr fun n => div_mul_cancel₀ _ (S.pos n).ne'
  filter_upwards [ae_all_iff.mpr S.bound] with x hx
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => dist_nonneg) fun n => by rw [dist_comm]; exact hx n

theorem LocalLimit.discrete (h : Profile η) (hp : 1 ≤ p)
    (S : Sampling μ ν ε) {G : (X → ℝ) → ℝ≥0∞} (H : LocalLimit μ η d p G) :
    SampleLimit p S (fun n => energy η (ν n) d p (ε n)) G := by
  obtain ⟨hq,hi,ho,hl,hr⟩ := h.scales (d+p) S.pos S.small S.rate
  constructor
  · intro φ hφ u v hu hv ht
    have hn := hφ.tendsto_atTop
    have ht' := H.below _ (fun n => show 0 < innerRadius (S.offset (φ n)) (ε (φ n)) by
      have := slack_pos (S.offset (φ n)) (ε (φ n))
      have := S.pos (φ n)
      unfold innerRadius
      positivity) (hi.comp hn) u (fun n => v n ∘ S.move (φ n)) hu
        (fun n => (hv n).comp_measurePreserving (S.push (φ n))) ht
    refine Gamma.factor_lower (hl.comp hn) ht' ?_
    filter_upwards [hn.eventually hq] with n hn'
    exact (h.sandwich d (S.pos _) (S.push _) (hv n) (S.nonneg _) (S.bound _) hn').1
  · intro u hu
    obtain ⟨v,hv,ht,he⟩ := H.recover _ (fun n => show 0 < outerRadius (S.offset n) (ε n) by
      have := slack_pos (S.offset n) (ε n)
      have := S.pos n
      unfold outerRadius
      positivity) ho u hu
    refine ⟨fun n => sample μ (S.points n) (S.move n) (v n),
      fun n => sample_mem _ _ _ _ _,sampled_limit hp hu hv ht S.push S.finite S.stagnates,?_⟩
    refine Gamma.factor_upper hr he ?_
    filter_upwards [hq] with n hn
    exact h.recovery d (S.pos _) (S.push _) (S.finite _) hp (hv n)
      (S.nonneg _) (S.bound _) hn

#print axioms Sampling.stagnates
#print axioms LocalLimit.discrete
end NonLocalLib.Kernel.RadialGraph
