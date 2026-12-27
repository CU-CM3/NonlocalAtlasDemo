module

public import NonLocalLib.Application.E4GainPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Comparing two close points through the admissible pair
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem near_seed (ha : 0 < α) (hd : 0 < δ) (hk : 0 < K)
    (hv : HolderOn v (ball 0 (3/4)) α K)
    (hh : 0 < h) (hh' : h ≤ 1) (hx : x ∈ ball (0:E) (1/2))
    (hz : z₀ ∈ ball x (sampling h (δ/α))) : |v x-v z₀| ≤ K*h^δ := by
  have hx' := ball_subset_ball (show (1:ℝ)/2 ≤ 3/4 by norm_num) hx
  have hz' := sample_subset hx hh hh' (div_pos hd ha) hz
  have ht : dist x z₀ ≤ h^(δ/α) := by
    rw [dist_comm]
    exact (mem_ball.mp hz).le.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
  refine (hv x hx' z₀ hz').trans (mul_le_mul_of_nonneg_left
    ((rpow_le_rpow dist_nonneg ht ha.le).trans_eq ?_) hk.le)
  rw [← rpow_mul hh.le,div_mul_cancel₀ _ ha.ne']

theorem close_points (hc : PowerBound μ p s q D (3/4) C)
    (hu : Normal μ p (s*p) u) (hv : v =ᵐ[μ.restrict (ball (0:E) 1)] u)
    (ha : 0 < α) (hd : 0 < δ) (hk : 0 < K)
    (h₀ : HolderOn v (ball 0 (3/4)) α K)
    (hD : δ*q+δ/α*dim E ≤ D) (hx : x ∈ ball (0:E) (1/2)) (hy : y ∈ ball (0:E) (1/2))
    (h : 0 < dist x y) (h' : dist x y < 1/4) :
    |v x-v y| ≤ (2*K+sampleConst μ q C)*dist x y^δ := by
  let ξ := y-x
  have he : dist x y = ‖ξ‖ := by rw [dist_comm,dist_eq_norm]
  rw [he] at h h' ⊢
  obtain ⟨z,hz,hg⟩ := good hc hu hv (div_pos hd ha) hD hx h h'
  have hz' : z+ξ ∈ ball y (sampling ‖ξ‖ (δ/α)) := by
    rw [mem_ball,show dist (z+ξ) y = dist z x from by
      simpa [ξ] using dist_add_right z x (y-x)]
    exact hz
  have hl := near_seed ha hd hk h₀ h (by linarith) hx hz
  have hr := near_seed ha hd hk h₀ h (by linarith) hy hz'
  rw [abs_sub_comm (v y)] at hr
  rw [abs_sub_comm] at hg
  refine (abs_sub_le (v x) (v z) (v y)).trans ?_
  have h₁ := abs_sub_le (v z) (v (z+ξ)) (v y)
  linarith only [h₁,hl,hr,hg]

end NonLocalLib.Application.E4.Gain
