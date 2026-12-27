module

public import NonLocalLib.Application.E4ForceBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Uniform interior energy from the sup and tail alone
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
def capEnergy (μ : Measure E) (p σ : ℝ) :=
  max 0 (costLimit μ p σ + expense p*((μ.restrict (ball (0:E) 1)).real univ * price μ p σ))

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem cap_nn (μ : Measure E) (p σ : ℝ) : 0 ≤ capEnergy μ p σ := le_max_left _ _

theorem half_energy (hp : 1 < p) (ha : 0 ≤ dim E+σ)
    (hu : Gain.Patch μ p σ u 1 1) (hg : Integrable (gain p (dim E+σ)) μ) :
    let τ := μ.restrict (ball (0:E) (1/2))
    Gain.Mass (τ.prod τ) (density p (dim E+σ) u) (capEnergy μ p σ) := by
  have hφ := ramp (0:E) 1 (by norm_num : (0:ℝ) < 1/4)
  have h₀ := handle_cost hp ha hu hg
  have h₁ := (square_cost hg).scale (expense_nn (zero_lt_one.trans hp))
  have h := h₀.add h₁
  have hm := Gain.dens_meas p (dim E+σ) hu.inside.measurable
  apply Gain.cut_square (ball_subset_ball (show (1:ℝ)/2 ≤ 1 by norm_num)) measurableSet_ball
  refine (h.smaller (hm.indicator (measurableSet_ball.prod measurableSet_ball))
    (indicator_nonneg (fun z _ => Gain.dens_pos _ _ _ z)) ?_).raise (le_max_right _ _)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu.cap,
    Measure.quasiMeasurePreserving_snd.ae hu.cap] with z hx hy
  exact bridge hp hφ hx hy _

#print axioms half_energy

end NonLocalLib.Application.E4.Force
