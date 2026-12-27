module

public import NonLocalLib.Application.E4GainClose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The full subcritical Hölder range on a normalized ball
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
theorem unit_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 2 ≤ p) (hs : 0 < s) (hs' : s < 1) (hd : 0 < δ)
    (hd' : δ < min (s*p/(p-1)) 1) :
    ∃ L > (0:ℝ), ∀ u, Normal μ p (s*p) u →
      precise μ u =ᵐ[μ.restrict (ball (0:E) 1)] u ∧
      HolderOn (precise μ u) (ball (0:E) (1/2)) δ L := by
  have hp' : 0 < p := by linarith
  obtain ⟨α,K,ha,hk,h⟩ := starting_modulus μ (show 1 < p by linarith) (mul_pos hs hp')
    (mul_lt_of_lt_one_left hp' hs')
  obtain ⟨q,D,C,hD,hc⟩ := arbitrary μ hp hs hs' hd' (δ/α*dim E)
  let M := 2*K+sampleConst μ q C
  let N := K/(1/4:ℝ)^δ
  have hn : 0 < N := by unfold N;positivity
  refine ⟨max M N,hn.trans_le (le_max_right _ _),?_⟩
  intro u hu
  obtain ⟨hv,hv'⟩ := h u hu
  refine ⟨hv,?_⟩
  intro x hx y hy
  by_cases he : x = y
  · subst y; simp [zero_rpow hd.ne']
  have ht := dist_pos.mpr he
  rcases lt_or_ge (dist x y) (1/4) with h₁|h₁
  · exact (close_points hc hu hv ha hd hk hv' hD hx hy ht h₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hi : ball (0:E) (1/2) ⊆ ball 0 (3/4) := ball_subset_ball (by norm_num)
  have h₂ : dist x y ≤ 1 := by
    rw [mem_ball] at hx hy
    linarith [dist_triangle_right x y (0:E)]
  refine (hv' x (hi hx) y (hi hy)).trans ?_
  refine (mul_le_of_le_one_right hk.le (rpow_le_one ht.le h₂ ha.le)).trans ?_
  exact le_trans (by unfold N;rw [div_mul_cancel₀ _ (by positivity)]) (mul_le_mul
    (le_max_right M N) (rpow_le_rpow (by norm_num) h₁ hd.le) (by positivity)
    (hn.le.trans (le_max_right _ _)))

#print axioms unit_bound

end NonLocalLib.Application.E4.Gain
