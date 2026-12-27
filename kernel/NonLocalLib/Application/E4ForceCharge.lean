module

public import NonLocalLib.Application.E4ForceCrossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Integrating the interaction against the active set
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
def charge (μ : Measure E) (p σ R U Y : ℝ) :=
  tariff p (dim E+σ) * (U^(p-1)*(R^(-σ)*price μ p σ) + Y)

theorem crossing_le (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R) (hd : 0 < d)
    (hU : 0 ≤ U) (hm : MeasurableSet S) (hS : S ⊆ ball o (R-R/4))
    (hx : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ U) (hz : ∀ x ∉ S, η x = 0)
    (hη : ∀ x, |η x| ≤ d) (hg : Integrable (gain p (dim E+σ)) μ)
    (hr : Remote μ p (dim E+σ) u) (ht : outside μ p σ u o R ≤ Y)
    (hi : Integrable (crossing (kernel (dim E+σ)) (gradient p u) η)
      ((μ.restrict (ball o R)).prod (μ.restrict (ball o R)ᶜ))) :
    |∫ z, crossing (kernel (dim E+σ)) (gradient p u) η z
      ∂(μ.restrict (ball o R)).prod (μ.restrict (ball o R)ᶜ)| ≤
      d * (charge μ p σ R U Y * μ.real S) := by
  let ν := μ.restrict (ball o R)
  let τ := μ.restrict (ball o R)ᶜ
  have hs : S ⊆ ball o R := hS.trans (ball_subset_ball (by linarith))
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi₁ : Gain.Mass ν (S.indicator (fun _ => (1:ℝ))) (μ.real S) := by
    refine ⟨(integrable_const (1:ℝ)).indicator hm,?_⟩
    unfold ν
    rw [integral_indicator hm, setIntegral_const,smul_eq_mul,mul_one,Measure.real,
      Measure.restrict_apply hm,inter_eq_left.mpr hs]
    exact le_rfl
  obtain ⟨hj,hk⟩ := shell_estimate hR hg o
  have hi₂ : Gain.Mass τ (shell (dim E+σ) o) (R^(-σ)*price μ p σ) := ⟨hj,hk⟩
  have hi₃ : Gain.Mass τ (far p (dim E+σ) u o) Y := ⟨hr o R hR,ht⟩
  have hi₄ : Gain.Mass τ (wing p (dim E+σ) U u o) (U^(p-1)*(R^(-σ)*price μ p σ)+Y) :=
    (hi₂.scale (rpow_nonneg hU _)).add hi₃
  have hb := (hi₁.prod hi₄ (indicator_nonneg (fun _ _ => zero_le_one))
    (wing_pos p _ hU u o)).scale (mul_nonneg (tariff_pos p (dim E+σ)).le hd.le)
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono_ae hi.abs hb.finite ?_).trans (hb.bound.trans_eq ?_))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := μ)
        (measurableSet_ball (x := o) (ε := R)).compl)] with z hz₁ hz₂
    exact cross_fee hp ha hR hS hz₂ hz₁ hz hη
  unfold charge
  ring

end NonLocalLib.Application.E4.Force
