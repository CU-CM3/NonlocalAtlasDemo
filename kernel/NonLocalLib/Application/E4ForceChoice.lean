module

public import NonLocalLib.Application.E4ForceFlatten
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Choosing two constants independently of the source exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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
structure Tune (δ γ C D K τ P : ℝ) : Prop where
  ratio : 0 < τ
  small : τ ≤ 1/4
  pos : 0 < P
  top : D ≤ P
  start : 2 ≤ P*(τ/8)^δ
  step : 2*(D+C*τ^γ*K*P) ≤ P*(τ/2)^δ

theorem choose_ratio (hd : δ < γ) (hC : 0 < C) (hK : 0 < K) :
    ∃ τ > (0:ℝ), τ ≤ 1/4 ∧ C*τ^γ*K ≤ (τ/2)^δ/4 := by
  let k := (1/2:ℝ)^δ/4
  have hk : 0 < k := by unfold k;positivity
  have hg := sub_pos.mpr hd
  let τ := min (1/4) ((k/(C*K))^((γ-δ)⁻¹))
  have ht : 0 < τ := by unfold τ;positivity
  refine ⟨τ,ht,min_le_left _ _,?_⟩
  have h : τ^(γ-δ) ≤ k/(C*K) := by
    refine (rpow_le_rpow ht.le (min_le_right _ _) hg.le).trans_eq ?_
    exact rpow_inv_rpow (by positivity) hg.ne'
  have h₀ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (mul_pos hC hK)).mp h)
    (show 0 ≤ τ^δ by positivity)
  rw [rpow_sub ht] at h₀
  rw [show τ/2 = τ*(1/2) by ring,mul_rpow ht.le (by norm_num)]
  unfold k at h₀
  field_simp at h₀ ⊢
  linarith only [h₀]

theorem tune (hd : δ < γ) (hC : 0 < C) (hD : 0 < D) (hK : 0 < K) :
    ∃ τ P, Tune δ γ C D K τ P := by
  obtain ⟨τ,ht,ht',hc⟩ := choose_ratio hd hC hK
  let P := max D (max (2/(τ/8)^δ) (4*D/(τ/2)^δ))
  have h₀ : D ≤ P := le_max_left _ _
  have h₁ : 2/(τ/8)^δ ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 4*D/(τ/2)^δ ≤ P := (le_max_right _ _).trans (le_max_right _ _)
  have hp := hD.trans_le h₀
  refine ⟨τ,P,ht,ht',hp,h₀,(div_le_iff₀ (by positivity)).mp h₁,?_⟩
  have h₃ := (div_le_iff₀ (by positivity)).mp h₂
  linarith only [h₃,mul_le_mul_of_nonneg_right hc hp.le]

theorem Tune.shrink (h : Tune δ γ C D K τ P) (hr : 0 < r) (hW : 0 < W) :
    2*((D*W+C*τ^γ*K*(P*W))*r^δ) ≤ P*W*(r*τ/2)^δ := by
  rw [show r*τ/2 = r*(τ/2) by ring,mul_rpow hr.le (half_pos h.ratio).le]
  have h₀ := mul_le_mul_of_nonneg_right h.step (show 0 ≤ W*r^δ by positivity)
  linarith only [h₀]

end NonLocalLib.Application.E4.Force
