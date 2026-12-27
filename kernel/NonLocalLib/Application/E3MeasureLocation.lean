module

public import NonLocalLib.Application.E3MeasureMove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A single height controls nearby centers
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

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem within_ball (hr : 0 < r) (hx : x ∈ ball o (r/4)) :
    ball x (r/2) ⊆ ball o r := by
  intro y hy
  rw [mem_ball] at hx hy ⊢
  linarith only [hr,hx,hy,dist_triangle y x o]

def MoveCost (N p σ K D : ℝ) := (2:ℝ)^N ≤ D^expo p ∧
  (2:ℝ)^σ*2^(N+σ)*K^(p-1) ≤ D^(p-1)

theorem choose_move (hp : 1 < p) (N σ K : ℝ) : ∃ D > (0:ℝ), MoveCost N p σ K D :=
  ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_rpow_atTop (expo_pos p)).eventually (eventually_ge_atTop ((2:ℝ)^N))).and
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually
        (eventually_ge_atTop ((2:ℝ)^σ*2^(N+σ)*K^(p-1)))))).exists

theorem moved (ho : Orders μ p σ) (hu : Profile μ p σ u) (hr : 0 < r)
    (hx : x ∈ ball o (r/4)) (hH : 0 < H) (hc : Control μ p σ u o r H)
    (hK : 0 < K) (hk : Loss μ p 4 K) (hD : 0 < D) (hd : MoveCost (dim E) p σ K D) :
    Control μ p σ u x (r/2) (D*H) := by
  constructor
  · have h₀ := (setIntegral_mono_set (hu.localQ o r hr) (Eventually.of_forall (pth_nn _ _))
      (Eventually.of_forall (within_ball hr hx))).trans hc.localPart
    have hh := vol_compare μ o hr (half_pos hr) two_pos (by linarith)
    rw [show μ.real (ball o (r/2)) = μ.real (ball x (r/2)) by
      rw [volume_formula μ o (half_pos hr),volume_formula μ x (half_pos hr)]] at hh
    have h₁ := hh.trans (mul_le_mul_of_nonneg_left hd.1 (vol_pos μ x (half_pos hr)).le)
    rw [mul_rpow hD.le hH.le,← mul_assoc]
    exact h₀.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have h₀ := (shrink_profile hc ho.exp ho.pos (show 0 < r/4 by positivity) (by linarith)
    (by norm_num : (0:ℝ) < 4) (by linarith) hH hu hK hk).distant
  have h₁ := move_tail hr hx (add_pos (dim_pos (E := E)) ho.pos) hu.remote
  rw [mul_rpow hK.le hH.le] at h₀
  rw [mul_rpow hD.le hH.le]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (r/2)^σ)).trans ?_
  rw [show r/2 = 2*(r/4) by ring,mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2:ℝ)^σ*2^(dim E+σ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd.2 (by positivity))
  unfold E4.Bound.outside at h₂
  linarith only [h₂]

end NonLocalLib.Application.E3.MeasureData
