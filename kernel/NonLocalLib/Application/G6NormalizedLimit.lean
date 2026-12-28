module

public import NonLocalLib.Application.G6SamplingLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The transport and density inputs to normalized graph energies -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G6.SamplingLimit
open MeasureTheory Filter Topology Module NonLocalLib.Kernel.RadialGraph

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure]
    {μ : Measure E} {η : ℝ → ℝ} {ρ : E → ℝ} {M r : ℝ}

variable [IsProbabilityMeasure μ] {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ}

/-- Rescale the sampled and limiting functions by the square root of
the corresponding mean degree. -/
def normalized (η : ℝ → ℝ) (ν : ℕ → Measure E) (ε : ℕ → ℝ)
    (n : ℕ) (u : E → ℝ) :=
  energy η (ν n) (finrank ℝ E) 2 (ε n)
    (down (degree η (ν n) (finrank ℝ E) (ε n)) u)

-- claim: G6-t1-6@1
/-- Theorem 1.6 and Lemma 4.1, pp. 33–36. Start with a bounded
density, a uniform small-ball lower bound, a finite radial mass,
matching and continuum inputs for the original energy. Prove the
normalized lower bound, construct recovery sequences and extract
compact subsequences. The limit applies the original continuum energy
to u / √(βρ). No convergence of empirical degrees is assumed. -/
theorem normalized_limit (h : Profile η) (D : Density m μ ρ M)
    (hi : Integrable (fun z => η ‖z‖) m) (V : SmallBalls μ (finrank ℝ E))
    (S : Sampling μ ν ε) {G : (E → ℝ) → ℝ≥0∞}
    (H : LocalLimit μ η (finrank ℝ E) 2 G) (J : LocalCompact μ η (finrank ℝ E) 2) :
    SampleLimit 2 S (normalized η ν ε) (fun u => G (down (fun x => mass η m * ρ x) u)) ∧
    SampleCompact 2 S (normalized η ν ε) := by
  obtain ⟨hu,hc⟩ := dirichlet h S H J
  have L := D.transported h hi V S
  have hm (n : ℕ) := h.measurable_degree (μ := ν n) (finrank ℝ E) (ε n)
  exact ⟨hu.normalized L hm (fun _ => energy_respects _ _ _ _),hc.normalized L hm⟩

#print axioms normalized_limit
end NonLocalLib.Application.G6.SamplingLimit
