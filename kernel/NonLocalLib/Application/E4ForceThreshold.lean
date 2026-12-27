module

public import NonLocalLib.Application.E4ForceDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Countably many truncations and their finite limit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
theorem Levels.chain (hw : Levels μ p σ b F G B w)
    (h : Budget p σ (dim E) b δ R F G A) (hp : 1 < p)
    (hs : 0 < σ) (hr : 0 < r) (hR : r ≤ R) (hl : 0 < L) (hj : Jump μ p L)
    (hm : μ.real B ≤ capacity μ r) (i : ℕ) :
    mass μ B w (levels (L*(A*r^δ)) ((1/2:ℝ)^δ) i) ≤ capacity μ r*massRatio (dim E)^i := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    exact (measureReal_mono (show active B w (levels (L*(A*r^δ)) ((1/2:ℝ)^δ) 0) ⊆ B from inter_subset_left) hw.finite).trans hm
  | succ i ih =>
    have hi : 0 < L*(A*r^δ) := mul_pos hl (mul_pos h.pos (by positivity))
    have hk : (0:ℝ) < (1/2:ℝ)^δ := by positivity
    have ht : 0 ≤ levels (L*(A*r^δ)) ((1/2:ℝ)^δ) i := by
      simpa only [levels_zero] using (levels_mono hi hk (Nat.zero_le i))
    rw [levels_next,pow_succ,← mul_assoc (capacity μ r),← capacity_dyad hr]
    apply hw.drop h hp hs (dyad_pos hr i) ((dyad_le hr i).trans hR) ht
      (by rwa [capacity_dyad hr]) hl hj
    rw [dyad_pow hr]
    ring

theorem threshold_le (hV : 0 < V) (hq : 0 < q) (hq' : q < 1) (i : ℕ) :
    levels V q i ≤ V/(1-q) := by
  rw [levels,← Finset.mul_sum,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hV.le
  rw [← tsum_geometric_of_lt_one hq.le hq']
  exact (summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun _ _ => by positivity)

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [NormedAddCommGroup E] [μ.IsAddHaarMeasure] in
theorem vanish (hB : MeasurableSet B) (hB' : μ B ≠ ∞) (_hw : Measurable w)
    (hq : 0 < q) (hq' : q < 1)
    (hm : ∀ i : ℕ, mass μ B w t ≤ C*q^i) :
    ∀ᵐ x ∂μ.restrict B, |w x| ≤ t := by
  have h₀ : Tendsto (fun i : ℕ => C*q^i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
  have he : μ.real (active B w t) = 0 :=
    le_antisymm (ge_of_tendsto h₀ (Eventually.of_forall hm)) ENNReal.toReal_nonneg
  rw [ae_iff,Measure.restrict_apply' hB]
  rw [inter_comm]
  simpa only [not_le,active] using (measureReal_eq_zero_iff (active_finite hB' w t)).mp he

end NonLocalLib.Application.E4.Force
