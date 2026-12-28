module

public import NonLocalLib.Application.P18SectionsEvents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional reconstruction of the approximate gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

theorem scaled_error (h : Tendsto (fun r => residual f (affine a x v) (ball x r) r / r)
      (𝓝[>] 0) (𝓝 0)) (hd : ‖d‖ = 1) :
    Tendsto (fun r => (sample f (offset x d r) r - affine a x v (offset x d r)) / r)
      (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := (h.comp triple).const_mul 27
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have he := deviation f (affine_continuous a x v) hr' (near hd x hr') (Subset.refl _)
  rw [mean_affine _ _ _ _ hr'] at he
  rw [abs_div,abs_of_pos hr']
  apply (div_le_div_of_nonneg_right he hr'.le).trans_eq
  simp only [Function.comp_apply]
  field_simp
  ring

theorem firstOrder.direction (h : firstOrder f x v) (hd : ‖d‖ = 1) :
    Tendsto (fun r => delta f x d r / (4*r)) (𝓝[>] 0) (𝓝 ⟪d,v⟫) := by
  obtain ⟨a,h⟩ := h
  have he := (((scaled_error h hd).sub
    (scaled_error h ((norm_neg _).trans hd))).div_const 4).add_const ⟪d,v⟫
  rw [sub_zero,zero_div,zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  simp only [delta,affine,offset,add_sub_cancel_left,real_inner_smul_left,inner_neg_left]
  field_simp
  ring

theorem firstOrder.energy (h : firstOrder f x v) :
    Tendsto (fun n => (delta f x (axes 0) (radius n) / (4*radius n))^2 +
      (delta f x (axes 1) (radius n) / (4*radius n))^2) atTop (𝓝 (‖v‖^2)) := by
  rw [← components v]
  exact (((h.direction (axes.orthonormal.1 0)).comp shrinking).pow 2).add
    (((h.direction (axes.orthonormal.1 1)).comp shrinking).pow 2)

end NonLocalLib.Application.P18.Sections
