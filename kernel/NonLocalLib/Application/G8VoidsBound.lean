module

public import NonLocalLib.Application.G8VoidsCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All graph minimizers have uniformly bounded energy for large n
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {μ : Measure E} {T : E → E} {u : E → ℝ}
    {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞} {M ζ : ℝ≥0∞} {x : E}

variable {D : Set E} {ρ : E → ℝ≥0∞} {ν : Measure E}
    {e : ℕ → ℝ} {cap : ℕ → ℝ≥0∞} {W : ℕ → E → ℝ≥0∞}
    {U : ℕ → E → ℝ} {C : ℝ≥0∞}

variable {v : E → ℝ} {γ : E → ℝ} {a b K : ℝ}

theorem uniform [ProperSpace E] [IsProbabilityMeasure μ] (ho : IsOpen D)
    (hl : ∀ i, L i ∈ D) (hi : Function.Injective L)
    (hg : ContinuousOn γ (D \ range L)) (hη : Profile η)
    (hw : ∀ n, ∀ x ∈ D \ range L, W n x ≤ ENNReal.ofReal (γ x))
    (hr : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, Minimizes z L g n d η (e n) (W n) (U n))
    {A : ℕ → E → E} (ha : ∀ᶠ n in atTop, Fits μ z n (e n) (A n))
    {B : ℝ} (hb : 0 < B) (hB : Growth μ d B) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ n in atTop, graph z L n d η (e n) (W n) (U n) ≤ M := by
  obtain ⟨a,h⟩ := buffer ho hl hi
  obtain ⟨C,hc,ht⟩ := h.trials g hg hw he
  refine ⟨edgeCost η C (lip g a) * ENNReal.ofReal (B*3^d),?_,?_⟩
  · unfold edgeCost
    finiteness
  filter_upwards [ha,ht,eventually_gt_atTop 0,hm] with n hh ht' hn hm'
  exact (hm'.2 _ (ht'.at_site (hr n))).trans
    (ht'.graph_bound hη (hr n) hn hh hB hb)

/-- Capped weights of (12), including the convention on the label
sites and the hard-constraint case. -/
def capped (L : ι → E) (γ : E → ℝ) (ζ : ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  if x ∈ range L then ζ else min (ENNReal.ofReal (γ x)) ζ

omit [MeasurableSpace E] [BorelSpace E] [MetricSpace E] in
theorem capped_site (γ : E → ℝ) (ζ : ℝ≥0∞) (i : ι) : capped L γ ζ (L i) = ζ :=
  ite_eq_left (mem_range_self i)

omit [MeasurableSpace E] [BorelSpace E] [MetricSpace E] in
theorem capped_le (γ : E → ℝ) (ζ : ℝ≥0∞) (x : E) (hx : x ∈ D \ range L) :
    capped L γ ζ x ≤ ENNReal.ofReal (γ x) := by
  rw [capped,ite_eq_right hx.2]
  exact min_le_left _ _

#print axioms uniform

end NonLocalLib.Application.G8.Voids
