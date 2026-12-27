module

public import NonLocalLib.Application.E3LowerGrowth
public import NonLocalLib.Application.E3LowerDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Absorbing the low moment at an adaptive radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def spread (V p A : ℝ) := 2^(p-1)*A/V

def slopeCost (N V p σ β D : ℝ) := 2/V*toll p β*(32*D)^(N⁻¹*σ)

theorem spread_pos (hV : 0 < V) (p : ℝ) (hA : 0 < A) : 0 < spread V p A := by
  unfold spread
  positivity

theorem slopeCost_pos (N p σ : ℝ) (hV : 0 < V) (hb : 0 < β) (hD : 0 < D) :
    0 < slopeCost N V p σ β D := by
  have := toll_pos p hb
  unfold slopeCost
  positivity

theorem absorption (hN : 0 < N) (hV : 0 < V) (hp : 1 < p) (hR : 0 < R)
    (hA : 0 < A) (ht : 0 < t) (he : D = spread V p A)
    (hr : r = radiusAt N R D (t^(p-1))) (hb : β = power N p σ)
    (h : V*r^N*t^(p-1) ≤ 2^(p-1)*(R^N*A) + toll p β*t^β*r^(N+σ)*J₁) :
    t^((1+β)*(p-1)) ≤ slopeCost N V p σ β D * R^σ*J₁ := by
  have hD := he.symm ▸ spread_pos hV p hA
  have hr' : 0 < r := hr.symm ▸ radius_pos _ hR hD (by positivity)
  have h₀ : V*r^N*t^(p-1) = 32*(2^(p-1)*(R^N*A)) := by
    rw [hr, radius_pow hN hR hD (by positivity), he,spread]
    field_simp
  have h₁ : V*r^N*t^(p-1) ≤ 2*(toll p β*t^β*r^(N+σ)*J₁) := by
    linarith only [h,h₀,show 0 < V*r^N*t^(p-1) by positivity]
  rw [rpow_add hr'] at h₁
  have h₂ := radius_shift hN hp hR hD ht σ hr
  rw [← hb] at h₂
  rw [restore_power ht, slopeCost]
  calc
    _ ≤ (2*(toll p β*t^β*(r^N*r^σ)*J₁)/(V*r^N))*t^(β*p)/t^β := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (le_div_iff₀' (by positivity)).mpr h₁
    _ = 2/V*toll p β*(r^σ*t^(β*p))*J₁ := by field_simp
    _ = _ := by rw [h₂]; ring

end NonLocalLib.Application.E3.Lower
