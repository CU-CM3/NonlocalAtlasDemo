module

public import NonLocalLib.Application.H7ContinueScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H7 · Three orders of comparison in the spectral parameter

For x between 0 and T^α the function r ↦ u(r x^(1/α)) solves the
same equation on the unit interval with coefficient q x. Comparing
the equations of two successive differences proves the sign of the
third difference. No representation formula is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Set Real

def fall (u : ℝ → ℝ) (x b : ℝ) := u x - u (x+b)

def bend (u : ℝ → ℝ) (x b : ℝ) := fall u x b - fall u (x+b) b

/-- Decrease of values, decrements and second differences. -/
structure Shape (u : ℝ → ℝ) (M : ℝ) : Prop where
  dec : ∀ {x y}, 0 ≤ x → x ≤ y → y ≤ M → u y ≤ u x
  gap : ∀ {x y b}, 0 ≤ x → x ≤ y → 0 ≤ b → y+b ≤ M → fall u y b ≤ fall u x b
  curve : ∀ {x y b}, 0 ≤ x → x ≤ y → 0 ≤ b → y+b+b ≤ M → bend u y b ≤ bend u x b

variable {α q T x y b r : ℝ} {u : ℝ → ℝ}

def path (α : ℝ) (u : ℝ → ℝ) (x : ℝ) := dilation (x ^ α⁻¹) u

theorem path_zero (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : path α u x 0 = u 0 := by
  simp [path, dilation]

theorem Mode.path_eq (h : Mode α q T u) (ha : 0 < α) (hT : 0 ≤ T)
    (hx : 0 ≤ x) (hx' : x ≤ T^α) : Mode α (q*x) 1 (path α u x) := by
  have hp := rpow_nonneg hx α⁻¹
  have he : x ^ α⁻¹ * 1 ≤ T := by
    rw [mul_one]
    apply (rpow_le_rpow_iff hp hT ha).mp
    rw [rpow_inv_rpow hx ha.ne']
    exact hx'
  have H := h.dilate ha hp he
  rw [rpow_inv_rpow hx ha.ne'] at H
  exact H

theorem Mode.first (h : Mode α q T u) (ha : 0 < α) (hT : 0 ≤ T)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T^α) :
    Equation α (q*x) 1 (fun r => path α u x r - path α u y r)
      (fun r => q*(y-x)*path α u y r) := by
  have H := (h.path_eq ha hT hx (hxy.trans hy)).sub (h.path_eq ha hT (hx.trans hxy) hy)
  simpa only [sub_self, zero_add, mul_sub] using H

theorem Mode.parameter_dec (h : Mode α q T u) (ha : 0 < α) (hT : 0 ≤ T)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hr : r ∈ Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T^α) :
    path α u y r ≤ path α u x r := by
  apply sub_nonneg.mp
  apply (h.first ha hT hx hxy hy).nonneg ha.le (mul_nonneg hq hx) _ _ hr
  · simp [path_zero]
  · intro t ht
    have hpos := (h.path_eq ha hT (hx.trans hxy) hy).nonneg ha.le
      (mul_nonneg hq (hx.trans hxy)) (by simpa only [path_zero]) (fun _ _ => le_rfl)
      (show t ∈ Icc 0 1 from ⟨ht.1.le,ht.2⟩)
    exact mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hxy)) hpos

theorem Mode.second (h : Mode α q T u) (ha : 0 < α) (hT : 0 ≤ T)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hb : 0 ≤ b) (hy : y+b ≤ T^α) :
    Equation α (q*x) 1
      (fun r => fall (fun z => path α u z r) x b - fall (fun z => path α u z r) y b)
      (fun r => q*b*(path α u (x+b) r - path α u (y+b) r) +
        q*(y-x)*fall (fun z => path α u z r) y b) := by
  have hx₁ := h.first ha hT hx (le_add_of_nonneg_right hb) ((add_le_add_left hxy b).trans hy)
  have hy₁ := h.first ha hT (hx.trans hxy) (le_add_of_nonneg_right hb) hy
  have H := hx₁.sub hy₁
  simp only [add_sub_cancel_left, ← mul_sub, fall] at H ⊢
  exact H

theorem Mode.parameter_gap (h : Mode α q T u) (ha : 0 < α) (hT : 0 ≤ T)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hr : r ∈ Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hb : 0 ≤ b) (hy : y+b ≤ T^α) :
    fall (fun z => path α u z r) y b ≤ fall (fun z => path α u z r) x b := by
  apply sub_nonneg.mp
  apply (h.second ha hT hx hxy hb hy).nonneg ha.le (mul_nonneg hq hx) _ _ hr
  · simp [fall, path_zero]
  · intro t ht
    have hc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    exact add_nonneg (mul_nonneg (mul_nonneg hq hb)
      (sub_nonneg.mpr (h.parameter_dec ha hT hq h₀ hc (add_nonneg hx hb)
        (add_le_add_left hxy b) hy)))
      (mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hxy))
        (sub_nonneg.mpr (h.parameter_dec ha hT hq h₀ hc (hx.trans hxy)
          (le_add_of_nonneg_right hb) hy)))

theorem Mode.bend_eq (h : Mode α q T u) (ha : 0 < α) (hT : 0 ≤ T)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hx' : x+b+b ≤ T^α) :
    Equation α (q*x) 1 (fun r => bend (fun z => path α u z r) x b)
      (fun r => 2*q*b*fall (fun z => path α u z r) (x+b) b) := by
  have H := h.second ha hT hx (le_add_of_nonneg_right hb) hb hx'
  convert H using 1
  · rfl
  funext r
  unfold fall
  ring

theorem Mode.parameter_shape (h : Mode α q T u) (ha : 0 < α) (hT : 0 ≤ T)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hr : r ∈ Icc (0:ℝ) 1) :
    Shape (fun z => path α u z r) (T^α) := by
  refine ⟨fun {_ _} => h.parameter_dec ha hT hq h₀ hr,
    fun {_ _ _} => h.parameter_gap ha hT hq h₀ hr, ?_⟩
  intro x y b hx hxy hb hy
  have hx' := (add_le_add_left (add_le_add_left hxy b) b).trans hy
  have H := (h.bend_eq ha hT hx hb hx').sub (h.bend_eq ha hT (hx.trans hxy) hb hy)
  apply sub_nonneg.mp
  apply H.nonneg ha.le (mul_nonneg hq hx) _ _ hr
  · simp [bend, fall, path_zero]
  · intro t ht
    have hc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [← mul_sub, ← mul_sub q]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq) hb)
        (sub_nonneg.mpr (h.parameter_gap ha hT hq h₀ hc (add_nonneg hx hb)
          (add_le_add_left hxy b) hb hy)))
      (mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hxy))
        (sub_nonneg.mpr (h.parameter_gap ha hT hq h₀ hc (hx.trans hxy)
          (le_add_of_nonneg_right hb) hb hy)))

end NonLocalLib.Application.H7Continue
