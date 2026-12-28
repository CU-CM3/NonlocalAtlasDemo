module

public import NonLocalLib.Application.E7FifthPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · An integrated pressure estimate in the full fractional range

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
The outer gradient term is controlled by the L¹ mass of the smooth
approximant, using (3.14)–(3.15). This also covers s ≥ 1/2 without a
time iteration. The coefficients c and k include the constants in the
two symmetric integral formulas (4.12) and (4.14).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

def pressureTerm (s c k μ : ℝ) (u : E → ℝ) (x : E) (G : E → ℝ) (y : E) :=
  radial (order E s) y * pair c k μ (u x) (G y) (u (x+y)) (u (x-y))

def budget (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (s c k d L M r : ℝ) :=
  nearCost c k d * L * (∫ y : E, gain 2 (order E s) y) +
    farCost (order E s) c k d r * (2*M)

structure Contact (d r : ℝ) (u : E → ℝ) (x : E) (G : E → ℝ) : Prop where
  bound : ∀ y : E, |G y| ≤ d*u x*‖y‖
  upper : ∀ y : E, ‖y‖ ≤ r → u (x+y) - u x ≤ G y + d*u x*‖y‖^2
  lower : ∀ y : E, ‖y‖ ≤ r → u (x-y) - u x ≤ -G y + d*u x*‖y‖^2

theorem pressure_estimate {G : E → ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hk : 0 < k) (hd : 0 < d) (hr : 0 < r) (hr' : r ≤ 1)
    (hcut : c*d*r ≤ k) (hμ : μ ∈ Icc (0:ℝ) (u x))
    (h₀ : ∀ x, 0 ≤ u x) (hx : 0 < u x) (hL : u x ≤ L)
    (hu : Integrable u) (hM : (∫ y, u y) ≤ M)
    (h : Contact d r u x G) (hi : Integrable (pressureTerm s c k μ u x G)) :
    (∫ y, pressureTerm s c k μ u x G y) ≤ u x * budget E s c k d L M r := by
  let α := order E s
  have hα : (finrank ℝ E:ℝ) < α := by unfold α order; linarith [hs.2]
  have hα' : α < (finrank ℝ E:ℝ)+2 := by unfold α order; linarith [hs.1]
  have hdim : 1 ≤ (finrank ℝ E:ℝ) := by exact_mod_cast finrank_pos (R:=ℝ) (M:=E)
  have h₁ := gain_int (volume : Measure E) hα hα'
  have h₂ : Integrable (fun y => u (x+y)+u (x-y)) :=
    (hu.comp_add_left x).add (hu.comp_sub_left x)
  have hF : 0 ≤ farCost α c k d r := by unfold farCost; positivity
  have hN : 0 ≤ nearCost c k d * L := by
    have := hx.trans_le hL
    unfold nearCost
    positivity
  have h₃ := ((h₁.const_mul (nearCost c k d * L)).add
    (h₂.const_mul (farCost α c k d r))).const_mul (u x)
  refine (integral_mono hi h₃ ?_).trans ?_
  swap
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (h₁.const_mul _) (h₂.const_mul _),
      integral_const_mul,integral_const_mul,
      integral_add (hu.comp_add_left x) (hu.comp_sub_left x),integral_add_left_eq_self,
      integral_sub_left_eq_self,budget]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by linarith only [hM]) hF)) hx.le
  intro y
  change pressureTerm s c k μ u x G y ≤ u x * (nearCost c k d * L * gain 2 α y +
      farCost α c k d r * (u (x+y)+u (x-y)))
  rw [mul_add]
  rcases le_total ‖y‖ r with hy|hy
  · apply le_add_of_le_of_nonneg _
      (mul_nonneg hx.le (mul_nonneg hF (add_nonneg (h₀ _) (h₀ _))))
    have hz := pair_near hc hk hd hx hL hμ (norm_nonneg y)
      ((mul_le_mul_of_nonneg_left hy (mul_pos hc hd).le).trans hcut) (h.bound y)
      (h.upper y hy) (h.lower y hy)
    have hR : 0 ≤ radial α y := by unfold radial; positivity
    refine (mul_le_mul_of_nonneg_left hz hR).trans_eq ?_
    rw [gain,min_eq_left (hy.trans hr'),Real.rpow_two]
    ring
  apply le_add_of_nonneg_of_le (mul_nonneg hx.le (mul_nonneg hN (gain_pos _ _ _)))
  exact pair_far hc hk hd hx hμ hr (hdim.trans hα.le) hy (h.bound y) (h₀ _) (h₀ _)

#print axioms pressure_estimate

end NonLocalLib.Application.E7Fifth
