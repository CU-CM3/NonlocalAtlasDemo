module

public import NonLocalLib.Application.E3MeasureGauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Stability of centered excess under perturbations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

def Stability (μ : Measure E) (p σ C : ℝ) :=
  ∀ (u v : E → ℝ) (o : E) (r : ℝ), Profile μ p σ u → Profile μ p σ v → 0 < r →
    globalValue μ p σ u o r ≤ C*(globalValue μ p σ v o r + gauge μ p σ (u-v) o r)

theorem stability (ho : Orders μ p σ) : ∃ C > (0:ℝ), Stability μ p σ C := by
  obtain ⟨C,hC,hc⟩ := choose_price μ ho.exp σ
  obtain ⟨K,hK,hk⟩ := choose_pair ho.exp
  refine ⟨2*C*K,by positivity,?_⟩
  intro u v o r hu hv hr
  have h₁ := global_nn μ p σ v o hr
  have h₂ := gauge_nn μ p σ (u-v) o hr
  apply remove_height (add_nonneg h₁ h₂)
  intro H hH hh
  have ha := Control.of_global ho.exp hr ((le_add_of_nonneg_right h₂).trans hh)
  rw [gauge_sym μ p σ u v] at hh
  have hb := of_gauge ho.exp hr ((le_add_of_nonneg_left h₁).trans hh)
  have h := paired (hv.shift ho _) (hv.sub hu ho.exp) ho.exp hr hH.le hK hk ha hb
  rw [show delta v (ballMean μ v o r)-(v-u) = delta u (ballMean μ v o r) by
    funext y;simp only [delta,Pi.sub_apply];ring] at h
  exact (hu.center ho hr (mul_pos hK hH) h hC hc).trans_eq (by ring)

def Scales (μ : Measure E) (p σ D C : ℝ) :=
  ∀ (u : E → ℝ) (o : E) (R r : ℝ), Profile μ p σ u → 0 < r → r ≤ R → R ≤ D*r →
    globalValue μ p σ u o r ≤ C*globalValue μ p σ u o R ∧
    gauge μ p σ u o r ≤ C*gauge μ p σ u o R

theorem scales (ho : Orders μ p σ) (hD : 0 < D) : ∃ C > (0:ℝ), Scales μ p σ D C := by
  obtain ⟨C,hC,hc⟩ := choose_price μ ho.exp σ
  obtain ⟨K,hK,hk⟩ := choose_loss μ ho.exp D
  refine ⟨2*C*K+2*K,by positivity,?_⟩
  intro u o R r hu hr hr' h
  have hR := hr.trans_le hr'
  exact ⟨(lower_excess hu ho hr hr' hD h hK hk hC hc).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (global_nn μ p σ u o hR)),
    (lower_gauge hu ho hr hr' hD h hK hk).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (gauge_nn μ p σ u o hR))⟩

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem supported (hp : 1 < p) (hr : 0 < r)
    (he : ∀ᵐ y ∂μ, y ∉ ball o (r/2) → v y = u y) :
    gauge μ p σ (u-v) o r = average μ (expo p) (u-v) o r := by
  have h : E4.Bound.outside μ p σ (u-v) o r = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [he] with y hy
    intro hy'
    have hv := hy (fun h => hy' (ball_subset_ball (half_le_self hr.le) h))
    simp only [far,Pi.sub_apply,hv,sub_self,abs_zero,Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero]
  simp only [gauge,tailSize,h,mul_zero,Real.zero_rpow (inv_pos.mpr (sub_pos.mpr hp)).ne',add_zero]

end NonLocalLib.Application.E3.MeasureData
