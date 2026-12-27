module

public import NonLocalLib.Application.E3LowerTally
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Radius and moment exponents for the first weighted test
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

def power (N p σ : ℝ) := (p-1)*σ/(N*p)

theorem power_range (hN : 0 < N) (hp : 1 < p) (hs : 0 < σ) (hl : σ < N) :
    0 < power N p σ ∧ power N p σ ≤ 1 := by
  have h : 0 < p-1 := by linarith
  have h₀ : 0 < p := by linarith
  unfold power
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hl.le h₀.le]

theorem radius_shift (hN : 0 < N) (hp : 1 < p) (hR : 0 < R) (hA : 0 < A)
    (ht : 0 < t) (σ : ℝ) (he : r = radiusAt N R A (t^(p-1))) :
    r^σ*t^(power N p σ*p) = R^σ*(32*A)^(N⁻¹*σ) := by
  have hp' : 0 < p := by linarith
  have he' : power N p σ*p = (p-1)*(N⁻¹*σ) := by unfold power;field_simp
  rw [he, radiusAt, mul_rpow hR.le (by positivity), ← rpow_mul (by positivity),
    div_rpow (by positivity) (by positivity), he',rpow_mul ht.le]
  field_simp

theorem large_radius (hN : 0 < N) (hR : 0 < R) (hA : 0 < A) (ht : 0 < t)
    (hr : R/4 ≤ radiusAt N R A t) : t ≤ 4^N*(32*A) := by
  have h := rpow_le_rpow (by positivity) hr hN.le
  rw [radius_pow hN hR hA ht,div_rpow hR.le (by norm_num : (0:ℝ) ≤ 4)] at h
  field_simp at h
  linarith

theorem restore_power (ht : 0 < t) (p β : ℝ) :
    t^((1+β)*(p-1)) = t^(p-1)*t^(β*p)/t^β := by
  rw [← rpow_add ht, ← rpow_sub ht]
  ring_nf

end NonLocalLib.Application.E3.Lower
