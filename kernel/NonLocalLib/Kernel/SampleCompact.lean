module

public import NonLocalLib.Kernel.SampleLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Sequential compactness of transported graph data -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology CellAverage

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {η : ℝ → ℝ} {d p : ℕ} {ε : ℕ → ℝ}

def LocalCompact (μ : Measure X) (η : ℝ → ℝ) (d p : ℕ) : Prop :=
  ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    ∀ v : ℕ → X → ℝ, (∀ n, MemLp (v n) p μ) →
    ∀ M : ℝ, (∀ᶠ n in atTop, (∫ x, ‖v n x‖^p ∂μ) ≤ M ∧ energy η μ d p (r n) (v n) ≤ M) →
    ∃ (φ : ℕ → ℕ) (u : X → ℝ), StrictMono φ ∧ MemLp u p μ ∧
      Tendsto (fun n => error μ p (v (φ n)) u) atTop (𝓝 0)

def SampleCompact (p : ℕ) (S : Sampling μ ν ε) (F : ℕ → (X → ℝ) → ℝ) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ v : ℕ → X → ℝ, (∀ n, MemLp (v n) p (ν (ψ n))) →
    ∀ M : ℝ, (∀ᶠ n in atTop, (∫ x, ‖v n x‖^p ∂ν (ψ n)) ≤ M ∧ F (ψ n) (v n) ≤ M) →
    ∃ (φ : ℕ → ℕ) (u : X → ℝ), StrictMono φ ∧ MemLp u p μ ∧
      Tendsto (fun n => error μ p (v (φ n) ∘ S.move (ψ (φ n))) u) atTop (𝓝 0)

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] [BorelSpace X] in
theorem Profile.positive (h : Profile η) {r : ℝ} (hr : 0 < r) (v : X → ℝ) :
    0 ≤ energy η μ d p r v := by
  exact div_nonneg (integral_nonneg fun z => mul_nonneg (h.nonneg _) (by positivity))
    (by positivity)

theorem LocalCompact.discrete (h : Profile η) (S : Sampling μ ν ε) (H : LocalCompact μ η d p) :
    SampleCompact p S (fun n => energy η (ν n) d p (ε n)) := by
  intro ψ hψ v hv M hM
  obtain ⟨hq,hi,_,hl,_⟩ := h.scales (d+p) S.pos S.small S.rate
  have hs := hψ.tendsto_atTop
  refine H _ (fun n => show 0 < innerRadius (S.offset (ψ n)) (ε (ψ n)) by
    have := slack_pos (S.offset (ψ n)) (ε (ψ n))
    have := S.pos (ψ n)
    unfold innerRadius
    positivity) (hi.comp hs) (fun n => v n ∘ S.move (ψ n))
    (fun n => (hv n).comp_measurePreserving (S.push (ψ n))) (2*M) ?_
  filter_upwards [hM,hs.eventually hq,hs.eventually
    (hl.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))] with n hn hp hc
  have h0 := (integral_nonneg fun x => pow_nonneg (norm_nonneg (v n x)) p).trans hn.1
  constructor
  · exact (Transport.norm_preserved (S.push _) (hv n)).trans_le (hn.1.trans (by linarith))
  · have h₁ := (h.sandwich d (S.pos _) (S.push _) (hv n) (S.nonneg _) (S.bound _) hp).1.trans hn.2
    have h₂ : 0 < innerRadius (S.offset (ψ n)) (ε (ψ n)) := by
      have := slack_pos (S.offset (ψ n)) (ε (ψ n))
      have := S.pos (ψ n)
      unfold innerRadius
      positivity
    have h₃ := (mul_le_mul_of_nonneg_right hc.le (h.positive (μ := μ) (d := d) (p := p)
      h₂ (v n ∘ S.move (ψ n)))).trans h₁
    change energy η μ d p (innerRadius (S.offset (ψ n)) (ε (ψ n))) _ ≤ 2*M
    linarith only [h₃]

#print axioms LocalCompact.discrete
end NonLocalLib.Kernel.RadialGraph
