module

public import NonLocalLib.Application.E3LowerPartner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Integrating in the partner variable on the inner ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

theorem short_row (hp : 1 < p) (hb : 0 < β) (hb' : β ≤ 1)
    (ha : 0 ≤ dim E+σ) (hr : 0 < r) (hr' : r ≤ R/4) (hx : x ∈ ball o (R/2))
    (hφ : Ramp o R (R/8) φ) (hx' : 0 ≤ u x)
    (hn : ∀ᵐ y ∂μ.restrict (ball o R), 0 ≤ u y)
    (hk : ∀ᵐ y ∂μ, shell (dim E+σ) x y ≤ K₀ x y)
    (hm : Lift μ u o R R (p-1) A)
    (hj : Integrable (fun y => |work p β 0 K₀ u φ (x,y)|) μ) :
    unitVol μ*r^(dim E)*level (u x)^(p-1) ≤
      2^(p-1)*(R^(dim E)*A) + toll p β*level (u x)^β*r^(dim E+σ)*
        (∫ y, |work p β 0 K₀ u φ (x,y)| ∂μ) := by
  let D := toll p β*level (u x)^β*r^(dim E+σ)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (toll_pos p hb).le
    (rpow_nonneg (level_pos _).le _)) (by positivity)
  have h₀ : ball x r ⊆ ball o (R-2*(R/8)) := by
    intro y hy
    rw [mem_ball] at hx hy ⊢
    linarith only [hx,hy,hr',dist_triangle y x o]
  have hi := h₀.trans (ball_subset_ball (show R-2*(R/8) ≤ R by linarith))
  have h₁ := hm.1.mono_set hi
  have h₂ := hj.integrableOn (s:=ball x r)
  have h₃ := integral_mono_ae (integrableOn_const (C:=level (u x)^(p-1))
    (s:=ball x r) (μ:=μ) measure_ball_lt_top.ne).integrable
    ((h₁.integrable.const_mul ((2:ℝ)^(p-1))).add (h₂.integrable.const_mul D)) (by
      filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hk,
        ae_mono (Measure.restrict_mono hi le_rfl) hn] with y hy hky hny
      exact partner hp hb hb' ha hr hy hky hx' hny
        (hφ.inner _ (h₀ (mem_ball_self hr))) (hφ.inner _ (h₀ hy)))
  rw [setIntegral_const,smul_eq_mul,volume_formula μ x hr,Pi.add_def,
    integral_add (h₁.integrable.const_mul _) (h₂.integrable.const_mul _),
    integral_const_mul,integral_const_mul] at h₃
  refine h₃.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hj
      (Eventually.of_forall fun _ => abs_nonneg _)) hD))
  exact (setIntegral_mono_set hm.1 (Eventually.of_forall fun _ =>
    rpow_nonneg (level_pos _).le _) (Eventually.of_forall fun _ => @hi _)).trans hm.2

end NonLocalLib.Application.E3.Lower
