module

public import NonLocalLib.Application.E4GainExpenses
public import NonLocalLib.Application.E4GainCutError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Domination outside the inner ball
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

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
def totalFee (s q H : ℝ) (u v : E → ℝ) (z : E × E) :=
  (pairs s q u z + pairs s q v z) +
    (rowsFee s q H (u-v) z + rowsFee s q H (u-v) z.swap)

omit [BorelSpace E] [MeasurableSpace E] in
theorem total_nn (s q : ℝ) (hH : 0 ≤ H) (u v : E → ℝ) (z : E × E) :
    0 ≤ totalFee s q H u v z :=
  add_nonneg (add_nonneg (pairs_nn _ _ _ _) (pairs_nn _ _ _ _))
    (add_nonneg (rows_nn _ _ hH _ _) (rows_nn _ _ hH _ _))

omit [BorelSpace E] in
theorem pay (hp : 2 ≤ p) (hβ : 1 ≤ β) (he : p-2+β = q)
    (hH : 0 < H) (hg : 0 < g) (hg' : g ≤ 1) (hφ : Ramp 0 r g φ)
    (hx : |u x-v x| ≤ 2) (hy : |u y-v y| ≤ 2) (s : ℝ) :
    0 ≤ core p (dim E+s*p) β u v φ (x,y) +
      cost p g * H^β * totalFee s q H u v (x,y) := by
  have hn := mul_nonneg (mul_nonneg (cost_nn hp g) (rpow_nonneg hH.le β))
    (total_nn s q hH.le u v (x,y))
  by_cases hz : x-y = 0
  · have hx' := sub_eq_zero.mp hz
    subst x
    simpa [core,test] using hn
  have hZ := rpow_pos_of_pos (norm_pos_iff.mpr hz) s
  have h₀ := tilted_lower (a := u x-u y) (b := v x-v y) (v := u x-v x) (w := u y-v y)
    hp hβ (by ring) (hφ.pos x) (hφ.pos y)
  have h₁ := scaled_loss hp (zero_lt_one.trans_le hβ) he hH hZ hg hx hy
    (cut_gap hg hg' (hφ.control x y)) (u x-u y) (v x-v y)
  rw [core_pair,← neg_le_iff_add_nonneg]
  refine (neg_le_neg (show radial (dim E+s*p) (x-y)*_ ≤ _ from
    (mul_le_mul_of_nonneg_left h₁ (rad_nn _ _)).trans_eq ?_)).trans ?_
  · simp only [totalFee,pairs,rowsFee,Prod.fst_swap,Prod.snd_swap,Pi.sub_apply,fee_flip s y x]
    unfold portion
    rw [← price_eq hz p s]
    ring
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left h₀ (rad_nn _ _)

end NonLocalLib.Application.E4.Gain
