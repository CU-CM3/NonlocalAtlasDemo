module

public import NonLocalLib.Application.G8VoidsSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bandwidth and empirical sampling force the weight cutoff to diverge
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

theorem speed {d n : ℕ} {c r : ℝ} (hd : 2 ≤ d) (hn : 0 < n)
    (hc : 0 < c) (hr : 0 < r) (hu : r ≤ c) (h : c * scale d n ≤ r) :
    c^2 * log n ≤ (n:ℝ) * r^2 := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := log_nonneg hp
  have h0 : 0 ≤ scale d n := rpow_nonneg (by positivity) _
  have he : log n / (n:ℝ) ≤ (r/c)^2 := by
    apply le_trans (b := (r/c)^d)
    · have hv := pow_le_pow_left₀ h0
        ((le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans h)) d
      rw [scale,rpow_inv_natCast_pow (by positivity) (by omega)] at hv
      exact hv
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hc).mpr hu) hd
  field_simp at he
  linarith only [he]

omit [BorelSpace E] in
theorem cutoff (h : Band μ z e) (hr : ∀ n, 0 < e n)
    (he : Tendsto e atTop (𝓝 0)) (hd : 2 ≤ d)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ n in atTop, ∀ T : E → E, MeasurePreserving T μ (empirical z n) →
      ENNReal.ofReal (c*scale d n) ≤ displacement μ T)
    (hz : ∀ n, cap n ≠ 0)
    (hv : Tendsto (fun n => scaleRatio n (e n) (cap n)) atTop (𝓝 0)) :
    Tendsto cap atTop (𝓝 ⊤) := by
  have hs : Tendsto (fun n : ℕ => (n:ℝ) * e n ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' _
      ?_ ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sq_pos_of_pos hc))
    filter_upwards [hl,h 1 one_pos,he.eventually (gt_mem_nhds hc),eventually_gt_atTop 0]
      with n hn hx hne hn'
    have hlow : ENNReal.ofReal (c*scale d n) ≤ cost μ (empirical z n) :=
      le_iInf fun T => le_iInf (hn T)
    rw [one_mul] at hx
    have hh : c * scale d n ≤ e n :=
      (ENNReal.ofReal_le_ofReal_iff (hr n).le).mp (hlow.trans hx.le)
    exact speed hd hn' hc (hr n) (le_of_lt hne) hh
  apply ENNReal.tendsto_nhds_top
  intro k
  filter_upwards [hv.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 from one_pos)),
    hs.eventually (eventually_gt_atTop (k:ℝ))] with n h₁ h₂
  change scaleRatio n (e n) (cap n) < 1 at h₁
  rw [scaleRatio,ENNReal.div_lt_iff (Or.inl (hz n)) (Or.inr (by finiteness)),one_mul] at h₁
  have hn := ENNReal.ofReal_le_ofReal (le_of_lt (show (k:ℝ) < n * (e n)^2 from h₂))
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_pow (hr n).le] at hn
  exact hn.trans_lt h₁

end NonLocalLib.Application.G8.Voids
