module

public import NonLocalLib.Application.E3MeasureGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The exact gap between the measure threshold and q-star
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

def margin (N p σ : ℝ) := σ/N + (p-1) - expo p

theorem above_one (hN : 1 ≤ N) (hs : s ∈ Ioo (0:ℝ) 1)
    (hp : 2-s/N < p) : 1 < p := by
  have h : s/N ≤ s := div_le_self hs.1.le hN
  linarith [hs.2]

theorem margin_pos (hN : 1 ≤ N) (hs : s ∈ Ioo (0:ℝ) 1)
    (hp : 2-s/N < p) : 0 < margin N p (s*p) := by
  have hN' := zero_lt_one.trans_le hN
  have hp' := above_one hN hs hp
  have h₀ := div_lt_div_of_pos_right (lt_mul_of_one_lt_right hs.1 hp') hN'
  have h₁ := div_pos hs.1 hN'
  exact sub_pos.mpr (max_lt (by linarith) (by linarith))

def coefficient (V N p σ k : ℝ) : ℝ :=
  (V/512)*4^(-(N+σ))*32^(-(σ/N))*k*(2^(margin N p σ)-1)*(1/8)^(margin N p σ)

theorem coefficient_pos (hV : 0 < V) (hk : 0 < k) (hm : 0 < margin N p σ) :
    0 < coefficient V N p σ k := by
  have h₀ := sub_pos.mpr (one_lt_rpow (show (1:ℝ)<2 by norm_num) hm)
  unfold coefficient;positivity

theorem radius_weight (hR : 0 < R) (hA : 0 < A) (ht : 0 < t) (N σ : ℝ) :
    (radiusAt N R A t)^(-σ) =
      R^(-σ)*32^(-(σ/N))*A^(-(σ/N))*t^(σ/N) := by
  rw [radiusAt,mul_rpow hR.le (by positivity),← rpow_mul (by positivity),
    show N⁻¹*(-σ) = -(σ/N) by ring,div_rpow (by positivity) ht.le,
    mul_rpow (by norm_num) hA.le,rpow_neg ht.le,div_inv_eq_mul]
  ring

end NonLocalLib.Application.E3.MeasureData
