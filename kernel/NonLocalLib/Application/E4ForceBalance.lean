module

public import NonLocalLib.Application.E4ForceInner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Integrating the cutoff error and the signed weak action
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
theorem square_cost (hg : Integrable (gain p (dim E+σ)) μ) :
    let ν := μ.restrict (ball (0:E) 1)
    Gain.Mass (ν.prod ν) (fun z => gain p (dim E+σ) (z.1-z.2))
      (ν.real univ * price μ p σ) := by
  let ν := μ.restrict (ball (0:E) 1)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  apply (Gain.Mass.constant ν (price μ p σ)).slices
    ((gain_meas _ _ _).comp (measurable_fst.sub measurable_snd)) (fun _ => gain_pos _ _ _)
  filter_upwards with x
  have hi := hg.comp_sub_left x
  refine ⟨hi.restrict,(setIntegral_le_integral hi
    (Eventually.of_forall (fun y => gain_pos _ _ (x-y)))).trans ?_⟩
  rw [integral_sub_left_eq_self]
  exact le_rfl

def costLimit (μ : Measure E) (p σ : ℝ) :=
  charge μ p σ 1 1 1 * μ.real (ball (0:E) (1-1/4))

theorem handle_cost (hp : 1 < p) (ha : 0 ≤ dim E+σ)
    (hu : Gain.Patch μ p σ u 1 1) (hg : Integrable (gain p (dim E+σ)) μ) :
    let ν := μ.restrict (ball (0:E) 1)
    Gain.Mass (ν.prod ν) (action p (dim E+σ) u (handle p u (hat 0 1 (1/4)))) (costLimit μ p σ) := by
  have hφ := ramp (0:E) 1 (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨hs,hc,ht⟩ := handle_space hp hu hφ hg
  obtain ⟨hi,he⟩ := hu.weak _ hs hc ht
  have hp' := zero_lt_one.trans hp
  have h := localize hp ha one_pos one_pos zero_le_one measurableSet_ball
    (Subset.refl _) hu.cap (fun _ hx => handle_vanish hp' u hx) (handle_bound hp' u hφ)
    hg hu.remote hu.tail hi
  dsimp only at h
  rw [he,zero_sub,abs_neg,one_mul] at h
  refine ⟨?_,(le_abs_self _).trans h⟩
  rw [Measure.prod_restrict]
  exact hi.restrict

end NonLocalLib.Application.E4.Force
