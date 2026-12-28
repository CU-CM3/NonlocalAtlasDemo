module

public import NonLocalLib.Application.G8VoidsTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing transports directly from the bandwidth hypothesis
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

/-- Use the transport map formulation of d-infinity on p. 34. -/
def cost (μ ν : Measure E) : ℝ≥0∞ :=
  ⨅ T : E → E, ⨅ _ : MeasurePreserving T μ ν, displacement μ T

/-- The bandwidth assumption, in positive comparison form. -/
def Band (μ : Measure E) (z : ℕ → E) (e : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, cost μ (empirical z n) < ENNReal.ofReal (c * e n)

def Fits (μ : Measure E) (z : ℕ → E) (n : ℕ) (r : ℝ) (T : E → E) :=
  MeasurePreserving T μ (empirical z n) ∧ ∀ᵐ y ∂μ, dist (T y) y ≤ r/2

omit [BorelSpace E] in
theorem Band.select (h : Band μ z e) :
    ∃ T : ℕ → E → E, ∀ᶠ n in atTop, Fits μ z n (e n) (T n) := by
  have he (n : ℕ) : ∃ T : E → E,
      cost μ (empirical z n) < ENNReal.ofReal (1/2 * e n) → Fits μ z n (e n) T := by
    by_cases hn : cost μ (empirical z n) < ENNReal.ofReal (1/2 * e n)
    · simp only [cost,iInf_lt_iff] at hn
      obtain ⟨T,hT,hv⟩ := hn
      refine ⟨T,fun _ => ⟨hT,?_⟩⟩
      filter_upwards [ENNReal.ae_le_essSup (μ := μ)
        (fun y => ENNReal.ofReal (dist (T y) y))] with y hy
      by_contra! hh
      apply hv.not_ge
      rw [show 1/2 * e n = e n/2 by ring]
      exact (ENNReal.ofReal_le_ofReal hh.le).trans hy
    exact ⟨id,fun hx => (hn hx).elim⟩
  choose T hT using he
  exact ⟨T,(h (1/2) (by norm_num)).mono fun n hn => hT n hn⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem small_label (he : Tendsto e atTop (𝓝 0)) (ho : IsOpen D) (hx : x ∈ D) :
    ∀ᶠ n in atTop, ball x (e n/2) ⊆ D := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < 2*r by positivity))] with n hn
  exact (ball_subset_ball (show e n/2 ≤ r by linarith only [show e n < 2*r from hn])).trans hs

end NonLocalLib.Application.G8.Voids
