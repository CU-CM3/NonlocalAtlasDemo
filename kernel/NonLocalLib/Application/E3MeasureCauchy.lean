module

public import NonLocalLib.Application.E3MeasureClose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The full right limit of averages and vanishing excess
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


variable {e bgt mns : ℝ → ℝ} {g₀ : ℕ → ℝ}
theorem near_zero (hr : 0 < r) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ r :=
  (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((eventually_le_nhds hr).filter_mono nhdsWithin_le_nhds)

theorem Iteration.limit (h : Iteration l R e bgt) (hK : 0 < K)
    (hn : Nearby l R K e mns) :
    ∃ v, Tendsto mns (𝓝[>] 0) (𝓝 v) ∧ |mns R-v| ≤ K*bgt R := by
  obtain ⟨A,hA,ha,ht⟩ := h.bottom
  have hc : Cauchy (map mns (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    have hh := (ht.sub_const A).const_mul K
    rw [sub_self,mul_zero] at hh
    obtain ⟨i,hi⟩ := (hh.eventually_lt_const (half_pos hε)).exists
    refine ⟨ball (mns (rad l R i)) (ε/2),?_,?_⟩
    · change ∀ᶠ t in 𝓝[>] (0:ℝ), mns t ∈ ball _ _
      filter_upwards [near_zero (h.pos i)] with t h₁
      rw [mem_ball,Real.dist_eq]
      exact (h.compare hK hn ha i h₁.1 h₁.2).trans_lt hi
    intro x hx y hy
    have h₁ := add_lt_add (mem_ball.mp hx) (mem_ball.mp hy)
    linarith only [dist_triangle_right x y (mns (rad l R i)),h₁]
  obtain ⟨v,hv⟩ := CompleteSpace.complete hc
  change Tendsto mns (𝓝[>] 0) (𝓝 v) at hv
  refine ⟨v,hv,?_⟩
  rw [abs_sub_comm]
  apply le_of_tendsto (hv.sub_const (mns R)).abs
  filter_upwards [near_zero h.initial] with t ht'
  have hh := h.compare hK hn ha 0 ht'.1 (show t ≤ rad l R 0 by rw [rad_zero];exact ht'.2)
  rw [rad_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hA) hK.le)

theorem Iteration.values (h : Iteration l R e bgt) :
    Tendsto (fun i => e (rad l R i)) atTop (𝓝 0) := by
  obtain ⟨A,_,_,ht⟩ := h.bottom
  have hh := ht.sub (ht.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun i => h.nonneg _ (h.pos i)) (fun i => le_sub_iff_add_le.mpr (h.telescope i))

end NonLocalLib.Application.E3.MeasureData
