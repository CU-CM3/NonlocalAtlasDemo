module

public import NonLocalLib.Application.E7FifthFrontPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Integrable majorants at the scale of the parabola

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
The variable z is ρy with ρ=√(a/L). In small orders the
outer kernel is integrable against the height bound alone. At
larger orders we retain the translated data for the mass estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

variable {v g p q h w H ρ σ ℓ m : ℝ} {G : E → ℝ}

theorem radial_scale (hρ : 0 < ρ) (α : ℝ) (y : E) :
    radial α y = ρ^α * radial α (ρ • y) := by
  unfold radial
  rw [norm_smul_of_nonneg hρ.le,Real.mul_rpow hρ.le (norm_nonneg _),
    ← mul_assoc,Real.rpow_neg hρ.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos hρ α).ne',one_mul]

structure Front (L H ρ : ℝ) (u : E → ℝ) (x : E) (G : E → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ u z
  bounded : ∀ z, u z ≤ L
  height : u x ≤ H
  ceiling : H ≤ 2*L
  grad : ∀ y, |G y| ≤ 2*H*(ρ*‖y‖)
  plus : ∀ y, u (x+y)-u x ≤ G y + 2*L*(ρ*‖y‖)^2
  minus : ∀ y, u (x-y)-u x ≤ -G y + 2*L*(ρ*‖y‖)^2

theorem near_radial (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hρ : 0 < ρ) (hμ : μ ∈ Icc (0:ℝ) (u x)) (f : Front L H ρ u x G)
    (hy : ‖ρ • y‖ ≤ 1) (s : ℝ) :
    pressureTerm s c k μ u x G y ≤
      ρ^(order E s)*H*pairCost c k*L*gain 2 (order E s) (ρ • y) := by
  have h' : ρ*‖y‖ ≤ 1 := by rwa [norm_smul_of_nonneg hρ.le] at hy
  have hn := front_near hc hk hL ⟨by positivity,h'⟩ hμ f.height f.ceiling (f.grad y)
    (f.nonneg _) (f.nonneg _) (f.plus y) (f.minus y)
  refine (mul_le_mul_of_nonneg_left hn (rad_nn (order E s) y)).trans_eq ?_
  rw [radial_scale hρ, gain, min_eq_left hy, Real.rpow_two,norm_smul_of_nonneg hρ.le]
  ring

theorem far_radial (hc : 0 < c) (hk : 0 < k) (hρ : 0 < ρ)
    (hμ : μ ∈ Icc (0:ℝ) (u x)) (f : Front L H ρ u x G)
    (hy : 1 ≤ ‖ρ • y‖) (s : ℝ) :
    pressureTerm s c k μ u x G y ≤
    ρ^(order E s)*H*(2*(k+c))*‖ρ • y‖^(1-order E s)*(u (x+y)+u (x-y)) := by
  have h' : 1 ≤ ρ*‖y‖ := by rwa [norm_smul_of_nonneg hρ.le] at hy
  have hn := front_far hc hk h' hμ f.height (f.grad y) (f.nonneg (x+y)) (f.nonneg (x-y))
  refine (mul_le_mul_of_nonneg_left hn (rad_nn (order E s) y)).trans_eq ?_
  rw [radial_scale hρ,← norm_smul_of_nonneg hρ.le, sub_eq_add_neg (1:ℝ) (order E s),
    Real.rpow_add (zero_lt_one.trans_le hy), Real.rpow_one]
  unfold radial
  ring

theorem low_radial (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hρ : 0 < ρ) (hμ : μ ∈ Icc (0:ℝ) (u x)) (f : Front L H ρ u x G)
    (y : E) (s : ℝ) :
    pressureTerm s c k μ u x G y ≤
      ρ^(order E s)*H*pairCost c k*L*
        (gain 2 (order E s) (ρ • y) + gain 1 (order E s-1) (ρ • y)) := by
  have hH := (f.nonneg x).trans f.height
  have hco : 0 ≤ pairCost c k := (by positivity : 0 ≤ 4*(k+c)).trans (cost_both hc hk)
  rw [mul_add]
  rcases le_total ‖ρ • y‖ 1 with hy|hy
  · exact le_add_of_le_of_nonneg (near_radial hc hk hL hρ hμ f hy _)
      (mul_nonneg (by positivity) (gain_pos _ _ _))
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (gain_pos _ _ _))
  apply (far_radial hc hk hρ hμ f hy s).trans
  rw [gain,min_eq_right hy,Real.one_rpow,mul_one,radial,neg_sub]
  have hsum : u (x+y)+u (x-y) ≤ 2*L := by
    linarith only [f.bounded (x+y),f.bounded (x-y)]
  linarith only [
    mul_le_mul_of_nonneg_left hsum
      (by positivity : 0 ≤ ρ^(order E s)*H*(2*(k+c))*‖ρ • y‖^(1-order E s)),
    mul_le_mul_of_nonneg_right (cost_both hc hk)
      (by positivity : 0 ≤ ρ^(order E s)*H*L*‖ρ • y‖^(1-order E s))]

theorem high_radial (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hρ : 0 < ρ) (hμ : μ ∈ Icc (0:ℝ) (u x)) (f : Front L H ρ u x G)
    (y : E) (hs : 1 ≤ order E s) :
    pressureTerm s c k μ u x G y ≤
      ρ^(order E s)*H*pairCost c k*L*gain 2 (order E s) (ρ • y) +
        ρ^(order E s)*H*(2*(k+c))*(u (x+y)+u (x-y)) := by
  have hH := (f.nonneg x).trans f.height
  have hco : 0 ≤ pairCost c k := (by positivity : 0 ≤ 4*(k+c)).trans (cost_both hc hk)
  have hpos := add_nonneg (f.nonneg (x+y)) (f.nonneg (x-y))
  rcases le_total ‖ρ • y‖ 1 with hy|hy
  · exact le_add_of_le_of_nonneg (near_radial hc hk hL hρ hμ f hy _) (by positivity)
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (gain_pos _ _ _))
  apply (far_radial hc hk hρ hμ f hy s).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hy (sub_nonpos.mpr hs))) hpos

#print axioms low_radial
#print axioms high_radial

end NonLocalLib.Application.E7Fifth
