module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A corrected interaction on a half interval

The measure on positive increments already contains the factor two.
Missing left interactions have s > x. On those increments a quadratic
correction uses both f(x) and f(s−x). Only a cubic remainder about the
origin is needed there. The bound is uniform even as x/s tends to one.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.HalfRow
open Set

def jump (u : ℝ → ℝ) (x s : ℝ) :=
  u x - u (x+s) + if s ≤ x then u x - u (x-s) else 0

def correction (f : ℝ → ℝ) (x s : ℝ) :=
  if s ≤ x then 0 else ((s-x)^2 - x^2) * (f x + f (s-x)) / 4

def defect (u f : ℝ → ℝ) (x s : ℝ) :=
  jump u x s + correction f x s - s^2 * f x

def barrier (x : ℝ) := x^2 + 2*x

def cost (x s : ℝ) := -jump barrier x s

def remainder (u : ℝ → ℝ) (f₀ z : ℝ) := u z - u 0 + f₀*z^2 / 2

/-- A one-sided Neumann Taylor bound at 0, a load modulus and the
ordinary centered fourth-order remainder on full interactions.
Here the local solution uses the right exterior continuation. -/
structure Regular (δ A : ℝ) (u f : ℝ → ℝ) : Prop where
  neumann : ∀ z ∈ Icc 0 (2*δ), |remainder u (f 0) z| ≤ A*z^3
  load : ∀ z ∈ Icc 0 δ, |f z - f 0| ≤ A*z
  centered : ∀ x ∈ Ico 0 1, ∀ s ∈ Icc 0 δ, s ≤ x →
    |2*u x - u (x+s) - u (x-s) - s^2*f x| ≤ A*s^4

variable {u f : ℝ → ℝ} {x s A δ : ℝ}

theorem full_cost (h : s ≤ x) : cost x s = 2*s^2 := by
  simp only [cost, jump, barrier, ite_eq_left h]
  ring

theorem edge_cost (h : x < s) : cost x s = s^2 + 2*(x+1)*s := by
  simp only [cost, jump, barrier, ite_eq_right h.not_ge]
  ring

theorem cost_ge (hx : 0 ≤ x) (hs : 0 ≤ s) : s^2 ≤ cost x s := by
  rcases le_or_gt s x with h | h
  · rw [full_cost h]
    linarith [sq_nonneg s]
  · rw [edge_cost h]
    exact le_add_of_nonneg_right (by positivity)

theorem decompose (u f : ℝ → ℝ) (h : x < s) :
    defect u f x s =
      remainder u (f 0) x - remainder u (f 0) (x+s) +
        ((s-x)^2-x^2) * ((f x-f 0) + (f (s-x)-f 0)) / 4 - s^2*(f x-f 0) := by
  simp only [defect, jump, correction, remainder, ite_eq_right h.not_ge]
  ring

/-- A direct estimate of the missing-neighbor defect. No third-order
coefficient or lower bound on the omitted first moment is used. -/
theorem edge_bound (hA : 0 ≤ A) (r : Regular δ A u f)
    (hx : 0 ≤ x) (h : x < s) (hs : s ≤ δ) :
    |defect u f x s| ≤ 11*A*s^3 := by
  have ps := hx.trans h.le
  have pd := ps.trans hs
  have px := h.le.trans hs
  have py : 0 ≤ s-x := sub_nonneg.mpr h.le
  have ly : s-x ≤ s := sub_le_self _ hx
  have fx := (r.load x ⟨hx,px⟩).trans (mul_le_mul_of_nonneg_left h.le hA)
  have fy := (r.load (s-x) ⟨py,ly.trans hs⟩).trans (mul_le_mul_of_nonneg_left ly hA)
  have rx := (r.neumann x ⟨hx,by linarith⟩).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h.le 3) hA)
  have ry := (r.neumann (x+s) ⟨by positivity,by linarith⟩).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show x+s ≤ 2*s by linarith) 3) hA)
  have c : |(s-x)^2 - x^2| ≤ s^2 :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (sq_nonneg x)).trans (pow_le_pow_left₀ py ly 2),
      (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ hx h.le 2)⟩
  have mix : |((s-x)^2-x^2)*((f x-f 0)+(f (s-x)-f 0))/4| ≤ s^2 * (A*s+A*s)/4 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul c ((abs_add_le _ _).trans (add_le_add fx fy)) (abs_nonneg _) (sq_nonneg _))
      (by norm_num)
  have last : |s^2*(f x-f 0)| ≤ s^2*(A*s) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left fx (sq_nonneg _)
  rw [decompose _ _ h]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add rx ry)) mix)) last).trans ?_)
  linarith only [show 0 ≤ A*s^3 by positivity]

/-- One bound for the interior and the whole boundary layer. -/
theorem relative (hA : 0 ≤ A) (r : Regular δ A u f)
    (hx : x ∈ Ico 0 1) (hs : s ∈ Icc 0 δ) :
    |defect u f x s| ≤ 6*A*δ^2 * cost x s := by
  have ps := hs.1
  have sq := pow_le_pow_left₀ ps hs.2 2
  rcases le_or_gt s x with h | h
  · have eq : defect u f x s = 2*u x-u (x+s)-u (x-s)-s^2*f x := by
      simp only [defect, jump, correction, ite_eq_left h]
      ring
    rw [eq,full_cost h]
    refine (r.centered x hx s hs h).trans ?_
    linarith only [mul_le_mul_of_nonneg_right sq (show 0 ≤ A*s^2 by positivity),
      show 0 ≤ A*δ^2*s^2 by positivity]
  · refine (edge_bound hA r hx.1 h hs.2).trans ?_
    rw [edge_cost h]
    linarith only [mul_le_mul_of_nonneg_right sq (show 0 ≤ 11*A*s by positivity),
      show 0 ≤ A*δ^2*s^2 by positivity, show 0 ≤ A*δ^2*s by positivity,
      mul_nonneg (show 0 ≤ A*δ^2*s by positivity) hx.1]

end NonLocalLib.Kernel.HalfRow
