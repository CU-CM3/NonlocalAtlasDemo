module

public import NonLocalLib.Application.E3MeasureGeometry
public import NonLocalLib.Application.E3MeasureFraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Sampling within a small ball centered at a large excursion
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

structure Sample (μ : Measure E) (o : E) (R A M : ℝ) (w u : E → ℝ) : Prop where
  off : ∀ᵐ y ∂μ, y ∉ ball o (R/2) → w y = 0
  first : IntegrableOn w (ball o R) μ
  second : IntegrableOn u (ball o R) μ
  mean₁ : (∫ y in ball o R, |w y| ∂μ) ≤ 2 * μ.real (ball o R) * A
  mean₂ : (∫ y in ball o R, |u y| ∂μ) ≤ 2 * μ.real (ball o R) * (M*A)

def Partners (x : E) (r t M Z : ℝ) (w u J : E → ℝ) :=
  ∀ y : E, dist x y ≤ 4*r → |w y| ≤ t/2 → |u y| ≤ 64*M*t → Z ≤ J y

theorem Sample.short (h : Sample μ o R A M w u) (hx : x ∈ ball o (R/2))
    (hR : 0 < R) (hA : 0 < A) (hM : 0 < M) (ht : 0 < t)
    (he : r = radiusAt (dim E) R A t) (hr : r ≤ R/2)
    (hj : Integrable J μ) (hn : ∀ y, 0 ≤ J y) (hZ : 0 ≤ Z)
    (hp : Partners x r t M Z w u J) :
    μ.real (ball x r)*Z/4 ≤ ∫ y, J y ∂μ := by
  have hi : ball x r ⊆ ball o R := by
    intro y hy
    rw [mem_ball] at hx hy ⊢
    linarith only [hx,hy,hr,dist_triangle y x o]
  have hv : μ.real (ball x r) = μ.real (ball o R)*(32*A/t) := by
    rw [he,small_volume μ o x hR hA ht]
  have h₁ : 2*μ.real (ball o R)*A ≤ μ.real (ball x r)/2*(t/2) := by
    rw [hv]
    have hh := vol_pos μ o hR
    field_simp
    norm_num
  have h₂ : 2*μ.real (ball o R)*(M*A) ≤ μ.real (ball x r)/4*(64*M*t) := by
    rw [hv]
    have hh := vol_pos μ o hR
    field_simp
    norm_num
  obtain ⟨h₃,h₄⟩ := scaled_row h.first hi h.mean₁ (half_pos ht) h₁
  obtain ⟨h₅,h₆⟩ := scaled_row h.second hi h.mean₂ (by positivity) h₂
  refine fraction measure_ball_lt_top.ne hZ h₃ h₅ h₄ h₆
    (fun _ => by positivity) (fun _ => by positivity) hj hn ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  intro hw hu
  have hr' := mem_ball.mp hy
  rw [dist_comm] at hr'
  exact hp y (by linarith [dist_nonneg (x:=x) (y:=y)])
    ((div_lt_one (half_pos ht)).mp hw).le ((div_lt_one (by positivity)).mp hu).le

end NonLocalLib.Application.E3.MeasureData
