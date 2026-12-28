module

public import NonLocalLib.Application.G8VoidsField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded energy competitors without imposing a global upper bound on the weights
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

omit [MeasurableSpace E] [BorelSpace E] in
theorem shell_compact [ProperSpace E] (L : ι → E) (a : ℝ) : IsCompact (shell L a) :=
  (isCompact_iUnion (fun i => isCompact_closedBall (L i) (3*a))).inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_id.dist (continuous_const (y := L i))))

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem Buffer.location (h : Buffer D L a) : shell L a ⊆ D \ range L := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
  refine ⟨h.free i hi,?_⟩
  rintro ⟨j,rfl⟩
  have he : a/2 ≤ dist (L j) (L j) := mem_iInter.mp hx.2 j
  rw [dist_self] at he
  linarith only [h.pos,he]

omit [MeasurableSpace E] [BorelSpace E] in
theorem Buffer.trials [ProperSpace E] (h : Buffer D L a) (g : ι → ℝ)
    (hg : ContinuousOn γ (D \ range L))
    (hw : ∀ n, ∀ x ∈ D \ range L, W n x ≤ ENNReal.ofReal (γ x))
    (he : Tendsto e atTop (𝓝 0)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ᶠ n in atTop, Trial L g (field L g a) (W n) (e n) C (lip g a) := by
  obtain ⟨B,hB⟩ := (shell_compact L a).exists_bound_of_continuousOn (hg.mono h.location)
  refine ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < a/4 by linarith only [h.pos]))]
    with n hn
  have hn' : 2 * e n ≤ a/2 := by linarith only [show e n < a/4 from hn]
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,extension_bound L g a,
    fun i _ hi => h.on g i (hi.trans (by linarith only [hn',h.pos])),?_⟩
  intro x y hd hd'
  have hs := h.where_changes g (hd.trans hn') hd'
  have hx := hB x hs
  rw [Real.norm_eq_abs] at hx
  exact (hw n x (h.location hs)).trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hx))

def Minimizes (z : ℕ → E) (L : ι → E) (g : ι → ℝ) (n d : ℕ) (η : ℝ → ℝ)
    (r : ℝ) (w : E → ℝ≥0∞) (u : E → ℝ) :=
  (∀ i, u (L i) = g i) ∧ ∀ v : E → ℝ, (∀ i, v (L i) = g i) →
    graph z L n d η r w u ≤ graph z L n d η r w v

end NonLocalLib.Application.G8.Voids
