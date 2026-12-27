module

public import NonLocalLib.Application.E4GainMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Keeping both endpoints in a ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]
def track (r : ℝ) (ξ : E) :=
  ball (0:E) r ∩ (fun x => x+ξ) ⁻¹' ball (0:E) r

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem track_sub (r : ℝ) (ξ : E) : track r ξ ⊆ ball (0:E) r := inter_subset_left

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem track_meas (r : ℝ) (ξ : E) : MeasurableSet (track r ξ) :=
  measurableSet_ball.inter (measurableSet_ball.preimage (measurable_id.add_const _))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem diff_meas (hw : Measurable w) (ξ : E) : Measurable (diff w ξ) :=
  (hw.comp (measurable_id.add_const ξ)).sub hw

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [NormedAddCommGroup E] in
theorem moment_meas (hw : Measurable w) (q : ℝ) : Measurable (fun x => |w x|^q) := by
  simp only [← Real.norm_eq_abs]
  exact hw.norm.pow_const _

omit [FiniteDimensional ℝ E] in
theorem Normal.double (h : Normal μ p σ u) (hi : S ⊆ ball (0:E) 1)
    (hj : ∀ x ∈ S, x+ξ ∈ ball (0:E) 1) :
    ∀ᵐ x ∂μ.restrict S, |diff u ξ x| ≤ 2 := by
  have hm := (measurePreserving_add_right μ ξ).restrict_preimage
    (show MeasurableSet (ball (0:E) 1) from measurableSet_ball)
  have hs : S ⊆ (fun x => x+ξ) ⁻¹' ball (0:E) 1 := fun _ hx => hj _ hx
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hi h.cap,
    ae_restrict_of_ae_restrict_of_subset hs (hm.quasiMeasurePreserving.ae h.cap)] with x hx hy
  change |u (x+ξ)| ≤ 1 at hy
  exact (abs_sub _ _).trans (by linarith)

def radiusCap (μ : Measure E) (q r : ℝ) := (μ.restrict (ball (0:E) r)).real univ * 2^q

theorem Normal.coarse (h : Normal μ p σ u) (hq : 0 ≤ q) (hr : r ≤ 1)
    (hi : S ⊆ ball (0:E) r) (hj : ∀ x ∈ S, x+ξ ∈ ball (0:E) 1) :
    Mass (μ.restrict S) (fun x => |diff u ξ x|^q) (radiusCap μ q r) := by
  have : IsFiniteMeasure (μ.restrict (ball (0:E) r)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hc := (Mass.constant (μ.restrict (ball (0:E) r)) ((2:ℝ)^q)).subset
    (fun _ => by positivity) hi
  refine hc.smaller (moment_meas (diff_meas h.inside.measurable _) _) (fun _ => by positivity) ?_
  filter_upwards [h.double (hi.trans (ball_subset_ball hr)) hj] with x hx
  exact rpow_le_rpow (abs_nonneg _) hx hq

end NonLocalLib.Application.E4.Gain
