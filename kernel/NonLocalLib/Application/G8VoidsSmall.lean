module

public import NonLocalLib.Application.G8VoidsSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing mean-square label defects under the two scale conditions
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

def labelError (ν : Measure E) (x : E) (a : ℝ) (d : ℕ) (r : ℝ) (T : E → E) (u : E → ℝ) :=
  ⨆ b ∈ ball x (r/4), (∫⁻ y in ball b (r/4), mismatch u a (T y) ∂ν) /
    ENNReal.ofReal r ^ d

theorem label_convergence (i : ι)
    (hr : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hη : ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ η t)
    (hh : μ = ν.withDensity ρ) (ho : IsOpen D) (hx : L i ∈ D)
    (hl : ∀ᵐ y ∂ν.restrict D, C ≤ ρ y) (hc : C ≠ 0) (hc' : C ≠ ⊤)
    (hz : ∀ n, cap n ≠ 0)
    (hv : Tendsto (fun n => scaleRatio n (e n) (cap n)) atTop (𝓝 0))
    (hw : ∀ n, W n (L i) = cap n) (hu : ∀ᶠ n in atTop, U n (L i) = g i)
    (hm : M ≠ ⊤) (hb : ∀ᶠ n in atTop, graph z L n d η (e n) (W n) (U n) ≤ M)
    {A : ℕ → E → E} (ha : ∀ᶠ n in atTop, Fits μ z n (e n) (A n)) :
    Tendsto (fun n => labelError ν (L i) (g i) d (e n) (A n) (U n)) atTop (𝓝 0) := by
  have h₁ := ENNReal.Tendsto.const_mul hv (Or.inr hm)
  have h₂ := ENNReal.Tendsto.const_mul h₁ (Or.inr (ENNReal.inv_ne_top.mpr hc))
  rw [mul_zero,mul_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hb,ha,small_label he ho hx,eventually_gt_atTop 0,hu] with n hn hT hs hn' hu'
  exact nearby (hr n) hn' hη hT.1 hT.2 hm (hz n) hn i (hw n) hu' hh hl hc hc' hs

end NonLocalLib.Application.G8.Voids
