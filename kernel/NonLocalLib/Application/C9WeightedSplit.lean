module

public import NonLocalLib.Application.C9EmbeddingSobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integrable three-region majorant for two singular powers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Weighted
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c d C t r : ℝ}
local notation "X" => Space n

open C9.Embedding Scale Rotation
open Dirichlet hiding far
open C10.Inversion (area)
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def weight (b : ℝ) (x : X) := ‖x‖^(-b)

theorem weight_nn (b : ℝ) (x : X) : 0 ≤ weight b x := by unfold weight;positivity

theorem raw_nn (s : ℝ) (x : X) : 0 ≤ raw s x := by unfold raw;positivity

def row (s b : ℝ) (x y : X) := raw s (x-y) * weight b y

theorem row_nn (s b : ℝ) (x y : X) : 0 ≤ row s b x y :=
  mul_nonneg (raw_nn _ _) (weight_nn _ _)

def major (s b t : ℝ) (x y : X) :=
  t^(s-(n:ℝ)) * near (n-b) t y + t^(-b) * near s t (x-y) +
    (3:ℝ)^((n:ℝ)-s) * far (s-b) t y

theorem majorizes (hs : 0 < s) (hb : s < b) (hn : b < n) (ht : 0 < t)
    (x y : X) (hx : ‖x‖ = 2*t) : row s b x y ≤ major s b t x y := by
  have h2 := norm_add_le (x-y) y
  rw [sub_add_cancel] at h2
  have h3 : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x-y)
  have a1 := mul_nonneg (Real.rpow_nonneg ht.le (s-(n:ℝ))) (near_nn (n-b) t y)
  have a2 := mul_nonneg (Real.rpow_nonneg ht.le (-b)) (near_nn s t (x-y))
  have a3 := mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) ((n:ℝ)-s)) (far_nn (s-b) t y)
  unfold row major
  by_cases h : ‖y‖ ≤ t
  · have he : near (n-b) t y = weight b y := by
      rw [near,ite_eq_left h,raw,weight,show (n:ℝ)-b-n = -b by ring]
    rw [he]
    have hu : raw s (x-y) ≤ t^(s-(n:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hu (weight_nn b y)]
  have hy := lt_of_not_ge h
  by_cases h' : ‖x-y‖ ≤ t
  · have he : near s t (x-y) = raw s (x-y) := by rw [near,ite_eq_left h']
    rw [he]
    have hu : weight b y ≤ t^(-b) := Real.rpow_le_rpow_of_nonpos ht hy.le (by linarith)
    linarith [mul_le_mul_of_nonneg_left hu (raw_nn s (x-y))]
  have hy' := ht.trans hy
  have he : raw s (x-y) * weight b y ≤ (3:ℝ)^((n:ℝ)-s) * far (s-b) t y := by
    have hL : ‖y‖ / 3 ≤ ‖x-y‖ := by linarith
    have hl := Real.rpow_le_rpow_of_nonpos (by positivity) hL (show s-(n:ℝ) ≤ 0 by linarith)
    refine (mul_le_mul_of_nonneg_right hl (weight_nn b y)).trans_eq ?_
    rw [far,ite_eq_left hy,raw,weight,Real.div_rpow hy'.le (by norm_num),
      show (n:ℝ)-s = -(s-n) by ring,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
      div_eq_mul_inv,mul_comm _ ((3:ℝ) ^ (s-n))⁻¹,mul_assoc,← Real.rpow_add hy',
      show s-(n:ℝ) + -b = s-b-n by ring]
  linarith

end NonLocalLib.Application.C9.Weighted
