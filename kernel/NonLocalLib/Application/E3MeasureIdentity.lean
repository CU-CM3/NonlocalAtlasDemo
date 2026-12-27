module

public import NonLocalLib.Application.E3MeasureExponent
public import NonLocalLib.Application.E3MeasurePartners
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The chosen test produces exactly the local moment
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

theorem factor_identity (hR : 0 < R) (hA : 0 < A) (ht : 0 < t) (V N p σ k : ℝ) :
    let r := radiusAt N R A t
    let β := margin N p σ
    V*r^N/128*((4*r)^(-(N+σ))*signal p (A/8) β k t)/4 =
      coefficient V N p σ k * R^(-σ) * A^(p-1-expo p) * t^(expo p) := by
  let r := radiusAt N R A t
  let β := margin N p σ
  have hr : 0 < r := radius_pos N hR hA ht
  have he : r^N*r^(-(N+σ)) = R^(-σ)*32^(-(σ/N))*A^(-(σ/N))*t^(σ/N) := by
    rw [← rpow_add hr,show N+ -(N+σ) = -σ by ring]
    exact radius_weight hR hA ht N σ
  have h₀ : (A/8/t)^β = A^β*(1/8:ℝ)^β*t^(-β) := by
    rw [show A/8/t = A*(1/8)*t⁻¹ by ring,mul_rpow (by positivity) (by positivity),
      mul_rpow hA.le (by norm_num),inv_rpow ht.le,rpow_neg ht.le]
  have h₁ : A^(p-1-expo p) = A^(-(σ/N))*A^β := by
    rw [← rpow_add hA]
    congr 1;unfold β margin;ring
  have h₂ : t^(expo p) = t^(σ/N)*t^(p-1)*t^(-β) := by
    rw [← rpow_add ht,← rpow_add ht]
    congr 1;unfold β margin;ring
  change V*r^N/128*((4*r)^(-(N+σ))*signal p (A/8) β k t)/4 = _
  rw [mul_rpow (by norm_num) hr.le,signal,h₀,h₁,h₂]
  unfold coefficient
  calc
    _ = V/512*4^(-(N+σ))*k*(2^β-1)*(1/8:ℝ)^β*
          (r^N*r^(-(N+σ))) * (t^(p-1)*A^β*t^(-β)) := by ring
    _ = _ := by rw [he]; unfold β; ring

end NonLocalLib.Application.E3.MeasureData
