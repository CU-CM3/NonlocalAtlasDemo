module

public import NonLocalLib.Application.E3LowerApproach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Fixing a single contraction for the whole iteration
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

def SmallRatio (p σ l : ℝ) : Prop := 0 < l ∧ l ≤ 1/4 ∧
  2*2^(p-1)*l^σ ≤ (1/2:ℝ)^(p-1)

theorem small_ratio (p : ℝ) (hs : 0 < σ) : ∃ l : ℝ, SmallRatio p σ l := by
  have he : Tendsto (fun x : ℝ => 2*2^(p-1)*x^σ) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_id.rpow_const (Or.inr hs.le) (x:=(0:ℝ))).tendsto
    simpa only [id_eq,zero_rpow hs.ne',mul_zero] using
      (h.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)).const_mul (2*2^(p-1))
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), SmallRatio p σ x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
      he.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^(p-1)))] with x hx hi hy
    exact ⟨hx,le_of_lt hi,le_of_lt hy⟩
  exact hh.exists

theorem improve_tail (hp : 1 < p) (h : SmallRatio p σ l)
    (hB : 0 < B) (hB' : 2*2^(p-1)*A ≤ B^(p-1)) (hT : 0 ≤ T₀) (hd : 0 ≤ d)
    (ht : t^(p-1) ≤ 2^(p-1)*l^σ*T₀^(p-1) + 2^(p-1)*A*d^(p-1)) :
    t ≤ T₀/2+B*d := by
  have e := sub_pos.mpr hp
  have h₀ := rpow_le_rpow (show 0 ≤ T₀/2 by positivity)
    (le_add_of_nonneg_right (show 0 ≤ B*d by positivity)) e.le
  have h₁ := rpow_le_rpow (show 0 ≤ B*d by positivity)
    (le_add_of_nonneg_left (show 0 ≤ T₀/2 by positivity)) e.le
  rw [show T₀/2 = 1/2*T₀ by ring,mul_rpow (by norm_num) hT] at h₀
  rw [mul_rpow hB.le hd] at h₁
  rw [show 1/2*T₀=T₀/2 by ring] at h₀
  have h₂ := (mul_le_mul_of_nonneg_right h.2.2 (by positivity : 0 ≤ T₀^(p-1))).trans h₀
  have h₃ := (mul_le_mul_of_nonneg_right hB' (by positivity : 0 ≤ d^(p-1))).trans h₁
  by_contra! h₄
  linarith only [ht,h₂,h₃,rpow_lt_rpow (by positivity) h₄ e]

end NonLocalLib.Application.E3.Lower
