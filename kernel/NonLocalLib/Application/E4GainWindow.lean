module

public import NonLocalLib.Application.E4GainTrack
public import NonLocalLib.Application.E4GainRows
public import NonLocalLib.Application.E4GainInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Reindexing pairs by their displacement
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
def window (s q r : ℝ) (u : E → ℝ) (z : E × E) :=
  ((ball (0:E) r) ×ˢ (ball (0:E) r)).indicator (pairs s q u) (z.2+z.1,z.2)

omit [μ.IsAddHaarMeasure] in
theorem pairs_meas (s q : ℝ) (hu : Measurable u) : Measurable (pairs s q u) := by
  unfold pairs portion
  simp only [← Real.norm_eq_abs]
  exact ((fee_meas s).comp (measurable_fst.sub measurable_snd)).mul
    ((((hu.comp measurable_fst).sub (hu.comp measurable_snd)).norm.div
      ((measurable_fst.sub measurable_snd).norm.pow_const s)).pow_const q)

theorem window_meas (s q r : ℝ) (hu : Measurable u) : Measurable (window s q r u) :=
  ((pairs_meas s q hu).indicator (measurableSet_ball.prod measurableSet_ball)).comp
    ((measurable_snd.add measurable_fst).prodMk measurable_snd)

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem window_pos (s q r : ℝ) (u : E → ℝ) (z : E × E) : 0 ≤ window s q r u z :=
  indicator_nonneg (fun z _ => pairs_nn _ _ _ z) _

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem window_eq (s q r : ℝ) (u : E → ℝ) (ξ : E) :
    (fun y => window s q r u (ξ,y)) =
      (track r ξ).indicator (fun y => fee s ξ * portion q (‖ξ‖^s) (diff u ξ y)) := by
  funext y
  simp only [window,indicator,mem_prod,track,mem_inter_iff,mem_preimage,and_comm,
    pairs,add_sub_cancel_left,diff]

theorem window_back (hu : Measurable u) (h : Mass (μ.prod μ) (window s q r u) D) :
    Mass ((μ.restrict (ball (0:E) r)).prod (μ.restrict (ball (0:E) r)))
      (pairs s q u) D := by
  rw [Measure.prod_restrict,← Mass.cut (measurableSet_ball.prod measurableSet_ball)]
  have h₁ := h.pull (measurePreserving_sub_prod μ μ) (window_meas _ _ _ hu)
  exact h₁.replace (Eventually.of_forall fun z => by
    simp only [window,add_sub_cancel,Prod.mk.eta])

end NonLocalLib.Application.E4.Gain
