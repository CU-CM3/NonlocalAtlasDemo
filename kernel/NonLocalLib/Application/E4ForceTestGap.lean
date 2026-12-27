module

public import NonLocalLib.Application.E4ForceReplacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · From the residual of the equation to truncation energy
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
def Residual (μ : Measure E) (p a b F G : ℝ) (B : Set E) (w : E → ℝ) : Prop :=
  ∀ (η : E → ℝ) (S : Set E) (d : ℝ), Space μ p a η → MeasurableSet S → S ⊆ B → 0 < d →
    (∀ x ∉ S, η x = 0) → (∀ x, |η x| ≤ d) →
    (∫ z, action p a w η z ∂μ.prod μ) ≤ d*(F*(μ.real S)^(1-b)+G*μ.real S)

omit [BorelSpace E] [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pair_gap (hp : 2 ≤ p) (t d a : ℝ) (w v : E → ℝ)
    (hx : η x = sat t d (w-v) x) (hy : η y = sat t d (w-v) y) :
    density p a η (x,y) ≤ steep p*(action p a w η (x,y)-action p a v η (x,y)) := by
  have h := sat_gap (a:=w x-w y) (b:=v x-v y) (x:=w x-v x) (y:=w y-v y)
    hp (by ring) t d
  simp only [density,steep,action,test,kernel,gradient,hx,hy,sat,
    E1Variation.flux_pressure,Pi.sub_apply]
  exact (mul_le_mul_of_nonneg_left h (rad_nn a (x-y))).trans_eq (by ring)

theorem Replacement.energy (h : Replacement μ p (dim E+σ) B w v)
    (hp : 2 ≤ p) (hw : Space μ p (dim E+σ) w)
    (hη : E1Admissible.Admissible μ B p (dim E+σ) 0 η)
    (he : η =ᵐ[μ] sat t d (w-v)) :
    amount μ p σ η ≤ steep p * (∫ z, action p (dim E+σ) w η z ∂μ.prod μ) := by
  have hp' : 1 < p := by linarith
  have h₁ := action_integrable hp' hw hη.1
  have h₂ := action_integrable hp' h.inside hη.1
  have hv : (∫ z, action p (dim E+σ) v η z ∂μ.prod μ) = 0 := h.solves η hη
  have hi := (h₁.sub h₂).const_mul (steep p)
  have hm : amount μ p σ η ≤ ∫ z, steep p *
      (action p (dim E+σ) w η z - action p (dim E+σ) v η z) ∂μ.prod μ := by
    refine integral_mono_ae hη.1.seminorm hi ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with z hx hy
    exact pair_gap hp t d _ _ _ hx hy
  rwa [integral_const_mul,integral_sub h₁ h₂,hv,sub_zero] at hm

end NonLocalLib.Application.E4.Force
