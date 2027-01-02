module

public import NonLocalLib.Kernel.BondCompactMinimum
public import NonLocalLib.Kernel.Lifting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A nonzero interval of signed coefficients with strict minimality
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SignedEquilibrium

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open BondMinimum Variational

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace X]

variable {A D : X →L[ℝ] X →L[ℝ] ℝ}

omit [CompleteSpace X] in
theorem small_coercive (ha : IsCoercive A) (D : X →L[ℝ] X →L[ℝ] ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → IsCoercive (A + t • D) := by
  obtain ⟨c,hc,h⟩ := ha
  refine ⟨c / (‖D‖+1),by positivity,fun t ht => ?_⟩
  have hh : |t| * ‖D‖ < c := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
    ((lt_div_iff₀ (by positivity : 0 < ‖D‖+1)).mp ht)
  refine ⟨c - |t| * ‖D‖,sub_pos.mpr hh,fun u => ?_⟩
  have hd : |D u u| ≤ ‖D‖ * ‖u‖ * ‖u‖ :=
    ((D u).le_opNorm u).trans (mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _))
  have he : -( |t| * (‖D‖ * ‖u‖ * ‖u‖)) ≤ t * D u u := by
    apply (neg_le_neg (mul_le_mul_of_nonneg_left hd (abs_nonneg t))).trans
    rw [← abs_mul]
    exact neg_abs_le _
  change (c - |t| * ‖D‖) * ‖u‖ * ‖u‖ ≤ A u u + t * D u u
  linarith only [h u,he]

omit [CompleteSpace X] in
theorem strict_minimum (ha : IsCoercive A) (hs : ∀ u v, A u v = A v u)
    (b : StrongDual ℝ X) {u : X} (hu : ∀ v, A u v = b v)
    (y : X) (hy : y ≠ u) : A u u / 2 - b u < A y y / 2 - b y := by
  obtain ⟨c,hc,h⟩ := ha
  have hpos : 0 < A (y-u) (y-u) := by
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    exact lt_of_lt_of_le (by positivity) (h _)
  simp only [map_sub] at hpos
  change 0 < (A y y - A u y) - (A y u - A u u) at hpos
  rw [hs y u] at hpos
  linarith only [hpos,hu y,hu u]

theorem small (ha : IsCoercive A) (ha' : ∀ u v, A u v = A v u)
    (hd : ∀ u v, D u v = D v u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ b : StrongDual ℝ X,
    ∃! u, (∀ v, A u v + t * D u v = b v) ∧
      ∀ y, y ≠ u → (A u u + t * D u u) / 2 - b u < (A y y + t * D y y) / 2 - b y := by
  obtain ⟨δ,hδ,h⟩ := small_coercive ha D
  refine ⟨δ,hδ,fun t ht b => ?_⟩
  let B := A + t • D
  have hs (u v) : B u v = B v u := by
    change A u v + t * D u v = A v u + t * D v u
    rw [ha' u,hd u]
  obtain ⟨u,hu,he⟩ := Variational.existsUnique B (h t ht) b
  exact ⟨u,⟨hu,strict_minimum (h t ht) hs b hu⟩,fun y hy => he y hy.1⟩

end NonLocalLib.Kernel.SignedEquilibrium
