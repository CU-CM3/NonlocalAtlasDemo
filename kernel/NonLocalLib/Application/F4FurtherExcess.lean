module

public import NonLocalLib.Application.F4FurtherSlides
public import NonLocalLib.Application.F4FurtherLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, nonnegative excess at a lower contact

We add the exact cost of the negative part to the extremal integral.
The resulting integrand controls both the radial component of the
center and the surplus of the solution over its supporting graph.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Pucci

variable {a b p σ δ R c : ℝ} {x y z : Space n} {u : Space n → ℝ}

def test (p : ℝ) (u : X → ℝ) (x y : X) (c δ : ℝ) :=
  patch u (strictSlide p x y c) x δ

def gap (p : ℝ) (u : X → ℝ) (x y : X) (c δ : ℝ) (z : X) :=
  if ‖z‖ < δ then 0 else u (x+z)-slide p y c (x+z)

def excess (a b σ p R : ℝ) (u : X → ℝ) (x y : X) (c δ : ℝ) (z : X) :=
  integrand a b σ (test p u x y c δ) x z + 6*b*G p x * bill σ p R z

def errorCost (p : ℝ) (x : X) (z : X) :=
  2*p^2*⟪x,z⟫^2*G p x

theorem Contact.test_at (h : Contact p u y c x) (hδ : 0 < δ) :
    test p u x y c δ x = u x := by
  simp [test,patch,hδ,strictSlide,h.touch]

theorem Contact.gap_pos (h : Contact p u y c x) (δ : ℝ) (z : X) :
    0 ≤ gap p u x y c δ z := by
  unfold gap
  split
  · exact le_rfl
  exact sub_nonneg.mpr (h.below _)

theorem Contact.test_bound (_h : Contact p u y c x) (δ : ℝ) (z : X) :
    slide p y c (x+z) - ‖z‖^2 + gap p u x y c δ z ≤ test p u x y c δ (x+z) := by
  unfold test patch gap strictSlide
  rw [dist_eq_norm,add_sub_cancel_left]
  split
  · rw [add_zero]
  linarith [sq_nonneg ‖z‖]

theorem Contact.low_jump (h : Contact p u y c x) (hu : ∀ z, 0 ≤ u z)
    (hp : 1 ≤ p) (hδ : 0 < δ) (hz : 2*p*‖z‖^2 ≤ 1) :
    errorCost p x z + gap p u x y c δ z - 6*G p x*p*‖z‖^2 ≤
      delta (test p u x y c δ) x z := by
  have hl := slide_jump hp hz (h.bounds hu).1 y c
  have ht := h.test_bound δ (-z)
  rw [norm_neg,← sub_eq_add_neg] at ht
  rw [h.touch] at hl
  rw [delta_eq,h.test_at hδ,errorCost]
  linarith [h.test_bound δ z,h.gap_pos δ (-z)]

theorem Contact.inner_control (h : Contact p u y c x) (hu : ∀ z, 0 ≤ u z)
    (ha : 0 < a) (hab : a ≤ b) (hp : 1 ≤ p) (hR : 2*p*R^2 = 1)
    (hδ : 0 < δ) (hz : ‖z‖ ≤ R) :
    weight σ z * a * (errorCost p x z + gap p u x y c δ z) ≤
      excess a b σ p R u x y c δ z := by
  have hp' : 0 < p := by linarith
  have hg := G_pos p x
  have hz' : 2*p*‖z‖^2 ≤ 1 := by
    rw [← hR]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity)
  have he : 0 ≤ errorCost p x z := by unfold errorCost; positivity
  have hh := mix_lower ha hab (add_nonneg he (h.gap_pos δ z))
    (by positivity) (h.low_jump hu hp hδ hz')
  rw [excess,integrand,bill,ite_eq_left hz]
  linarith [mul_le_mul_of_nonneg_left hh (weight_nonneg σ z)]

theorem Contact.excess_nonneg (h : Contact p u y c x) (hu : ∀ z, 0 ≤ u z)
    (ha : 0 < a) (hab : a ≤ b) (hp : 1 ≤ p) (hR : 2*p*R^2 = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ R) (z : X) :
    0 ≤ excess a b σ p R u x y c δ z := by
  have hg := G_pos p x
  have hw := weight_nonneg σ z
  by_cases hz : ‖z‖ ≤ R
  · refine le_trans ?_ (h.inner_control hu ha hab hp hR hδ hz)
    have he : 0 ≤ errorCost p x z := by unfold errorCost; positivity
    exact mul_nonneg (mul_nonneg hw ha.le) (add_nonneg he (h.gap_pos δ z))
  have h' : ¬ ‖z‖ < δ := not_lt.mpr (hδ'.trans (le_of_not_ge hz))
  have hd : 0-6*G p x ≤ delta (test p u x y c δ) x z := by
    rw [delta_eq,h.test_at hδ]
    simp only [test,patch,dist_eq_norm,add_sub_cancel_left,sub_right_comm x z x,
      sub_self,zero_sub,norm_neg,ite_eq_right h']
    linarith [hu (x+z),hu (x-z),(h.bounds hu).2]
  have hm := mix_lower ha hab le_rfl (by positivity) hd
  rw [excess,integrand,bill,ite_eq_right hz]
  linarith [mul_le_mul_of_nonneg_left hm hw]

#print axioms Contact.excess_nonneg

end NonLocalLib.Application.F4.Weak
