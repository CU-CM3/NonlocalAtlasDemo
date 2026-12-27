module

public import NonLocalLib.Application.C9EmbeddingSobolev
public import NonLocalLib.Application.C10Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation in the translated scalar Riesz kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Morrey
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


def changeK (s : ℝ) (h x : X) := raw s x - raw s (x-h)

def coeff (n : ℕ) (s : ℝ) := ‖s-(n:ℝ)‖ * (1/2:ℝ)^(s-n-1)

def envelope (s : ℝ) (h x : X) :=
  near s (2*‖h‖) x + near s (3*‖h‖) (x-h) +
    (coeff n s * ‖h‖) * far (s-1) (2*‖h‖) x

theorem far_control (hn : s < n) {x h : X} (hx : 2*‖h‖ < ‖x‖) :
    ‖changeK s h x‖ ≤ (coeff n s * ‖h‖) * raw (s-1) x := by
  let p := s-(n:ℝ)
  have hp : p < 0 := sub_neg.mpr hn
  have hx' : 0 < ‖x‖ := by linarith [norm_nonneg h]
  have hlo : ‖x‖ / 2 ≤ ‖x-h‖ := by linarith [norm_sub_norm_le x h]
  have hd : ∀ r ∈ Ici (‖x‖/2), DifferentiableAt ℝ (fun r => r^p) r :=
    fun r hr => (Real.hasDerivAt_rpow_const (Or.inl
      ((show 0 < ‖x‖/2 by positivity).trans_le (mem_Ici.mp hr)).ne')).differentiableAt
  have hm : ∀ r ∈ Ici (‖x‖/2), ‖deriv (fun y => y^p) r‖ ≤ ‖p‖ * (‖x‖/2)^(p-1) := by
    intro r hr
    have hr' : 0 < r := (show 0 < ‖x‖/2 by positivity).trans_le (mem_Ici.mp hr)
    rw [Real.deriv_rpow_const,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hr
      (by linarith)) (norm_nonneg _)
  have hnorm : ‖‖x‖ - ‖x-h‖‖ ≤ ‖h‖ := by simpa using abs_norm_sub_norm_le x (x-h)
  have hL : ‖‖x‖^p-‖x-h‖^p‖ ≤ ‖p‖ * (‖x‖/2)^(p-1) * ‖h‖ :=
    ((convex_Ici _).norm_image_sub_le_of_norm_deriv_le hd hm hlo
      (show ‖x‖ ∈ Ici (‖x‖/2) by rw [mem_Ici];linarith)).trans
      (mul_le_mul_of_nonneg_left hnorm (by positivity))
  refine hL.trans_eq ?_
  rw [show ‖x‖/2 = 1/2 * ‖x‖ by ring,Real.mul_rpow (by norm_num) hx'.le,
    coeff,raw,show s-1-(n:ℝ) = p-1 by unfold p;ring]
  unfold p
  ring

theorem envelope_bound (hn : s < n) (h x : X) :
    ‖changeK s h x‖ ≤ envelope s h x := by
  have hC : 0 ≤ coeff n s := by unfold coeff;positivity
  unfold envelope
  by_cases hx : ‖x‖ ≤ 2*‖h‖
  · have h' : ‖x-h‖ ≤ 3*‖h‖ := by linarith [norm_sub_le x h]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (far_nn _ _ _))
    rw [near,near,ite_eq_left hx,ite_eq_left h']
    exact (norm_sub_le _ _).trans_eq (by
      rw [Real.norm_of_nonneg (by unfold raw;positivity : 0 ≤ raw s x),
        Real.norm_of_nonneg (by unfold raw;positivity : 0 ≤ raw s (x-h))])
  rw [far,ite_eq_left (not_le.mp hx)]
  exact le_add_of_nonneg_of_le (add_nonneg (near_nn _ _ _) (near_nn _ _ _))
    (far_control hn (not_le.mp hx))

end NonLocalLib.Application.C9.Morrey
