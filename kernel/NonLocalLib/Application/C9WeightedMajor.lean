module

public import NonLocalLib.Application.C9WeightedSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating a majorant for the weighted potential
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


def schur (n : ℕ) (s b : ℝ) :=
  (headMass n (n-b) + headMass n s + (3:ℝ) ^ ((n:ℝ)-s) * headMass n (b-s)) /
    (2:ℝ)^(s-b)

theorem schur_nn (hs : 0 < s) (hb : s < b) (hn : b < n) : 0 ≤ schur n s b := by
  have h1 := head_nn n (sub_pos.mpr hn)
  have h2 := head_nn n hs
  have h3 := head_nn n (sub_pos.mpr hb)
  unfold schur
  positivity

variable [NeZero n]

theorem tail_integral (hs : s < 0) (ht : 0 < t) :
    Integrable (far (n:=n) s t) ∧
    (∫ x : X, far s t x) = headMass n (-s) * t^s := by
  have h : far (n:=n) s t = fun x : X => shell n s t ‖x‖ := by
    funext x
    simp [far,raw,shell,not_lt.mpr hs.le]
  rw [h,headMass]
  obtain ⟨hi,he⟩ := shells (n:=n) ht hs.ne
  exact ⟨hi,by rw [he,abs_of_neg hs];ring⟩

theorem major_mass (hs : 0 < s) (hb : s < b) (hn : b < n) (ht : 0 < t)
    (x : X) (hx : ‖x‖ = 2*t) : Integrable (major s b t x) ∧
    (∫ y, major s b t x y) = schur n s b * ‖x‖^(s-b) := by
  obtain ⟨ha,ea⟩ := near_mass (n:=n) (sub_pos.mpr hn) ht
  obtain ⟨hb',eb⟩ := near_mass (n:=n) hs ht
  obtain ⟨hc,ec⟩ := tail_integral (n:=n) (sub_neg.mpr hb) ht
  have hi := ha.const_mul (t^(s-(n:ℝ)))
  have hj : Integrable (fun y => t^(-b) * near s t (x-y)) :=
    (hb'.comp_sub_left x).const_mul _
  have hk := hc.const_mul ((3:ℝ)^((n:ℝ)-s))
  have hij : Integrable (fun y => t^(s-(n:ℝ)) * near (n-b) t y +
      t^(-b) * near s t (x-y)) := hi.add hj
  refine ⟨hij.add hk,?_⟩
  rw [show -(s-b) = b-s by ring] at ec
  unfold major
  rw [integral_add hij hk,integral_add hi hj,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_sub_left_eq_self _ volume x,ea,eb,ec,hx,
    Real.mul_rpow (by norm_num) ht.le,schur,← mul_assoc _ ((2:ℝ)^(s-b)) _,
    div_mul_cancel₀ _ (by positivity)]
  have h1 : t^(s-(n:ℝ)) * t^((n:ℝ)-b) = t^(s-b) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have h2 : t^(-b) * t^s = t^(s-b) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [mul_left_comm _ (headMass n (n-b)),h1,mul_left_comm _ (headMass n s),h2]
  ring

theorem row_mass (hs : 0 < s) (hb : s < b) (hn : b < n) {x : X} (hx : x ≠ 0) :
    Integrable (row s b x) ∧ (∫ y, row s b x y) ≤ schur n s b * ‖x‖^(s-b) := by
  have ht := half_pos (norm_pos_iff.mpr hx)
  have hx' := (mul_div_cancel₀ ‖x‖ (two_ne_zero (α:=ℝ))).symm
  obtain ⟨hi,he⟩ := major_mass hs hb hn ht x hx'
  have h := majorizes hs hb hn ht x
  have hj : Integrable (row s b x) := by
    refine hi.mono' (by apply Measurable.aestronglyMeasurable;unfold row raw weight;fun_prop) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (row_nn _ _ _ _)]
    exact h y hx'
  exact ⟨hj, (integral_mono hj hi (fun y => h y hx')).trans_eq he⟩

end NonLocalLib.Application.C9.Weighted
