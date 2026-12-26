module

public import NonLocalLib.Application.F4CoverAbundance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, directional estimates and variation of supergradients
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

theorem Abundant.direction (h : Abundant u x p F r) (hr : 0 < r) (hv : v ≠ 0) :
    ∃ z ∈ capSet u x p F r, ‖z‖ < 7*r/8 ∧ r/2 * ‖v‖ ≤ ⟪v,z⟫ := by
  let w := (3*r/4/‖v‖) • v
  have hv' := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 3*r/4 := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hv'.ne']
  have hh := (mul_pos (mass_pos n) (pow_pos hr n)).trans_le (h _ hw)
  obtain ⟨z,hz,hz'⟩ := nonempty_of_measure_ne_zero (fun h0 => by
    rw [measureReal_def,h0,ENNReal.toReal_zero] at hh; exact hh.false)
  refine ⟨z,hz',?_,?_⟩
  · linarith [dist_triangle z w 0,dist_zero_right w,dist_zero_right z,mem_ball.mp hz]
  have he : ⟪v,w⟫ = 3*r/4 * ‖v‖ := by
    unfold w
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have ht := (le_abs_self _).trans (abs_real_inner_le_norm v (w-z))
  rw [inner_sub_right,he,← dist_eq_norm,dist_comm] at ht
  nlinarith [mul_lt_mul_of_pos_left (mem_ball.mp hz) hv']

theorem Touch.move (h : Touch u x p) (hu : Hyp a b σ u f)
    (hy : y ∈ ball (0:X) 3) (hv : tangent u y v) (hz : ‖z‖ ≤ 2) :
    ⟪p-v,z⟫ ≤ ⟪p-v,y-x⟫ + gapAt u x p z := by
  have hh := hv _ (h.near hz)
  have hs := h.affine.upper hy
  have hl := (le_max_left _ _).trans (hu.dominate (h.near hz))
  rw [inner_sub_right,inner_add_right] at hh
  rw [gapAt,inner_sub_left,inner_sub_left,inner_sub_right v y x]
  linarith

theorem Touch.variation (h : Touch u x p) (hu : Hyp a b σ u f)
    (hg : Abundant u x p F r) (hF : 0 ≤ F) (hr : r ∈ Ioc 0 2)
    (hd : dist y x ≤ r/4) (hv : tangent u y v) : dist v p ≤ 4*F*r := by
  have hr' := hr.1
  by_cases he : p = v
  · rw [he, dist_self]
    positivity
  have hy : y ∈ ball (0:X) 3 := by
    rw [mem_ball]
    linarith [dist_triangle y x 0,mem_ball.mp h.contact.1,hr.2]
  have hne := sub_ne_zero.mpr he
  have hv' := norm_pos_iff.mpr hne
  obtain ⟨z,hz,hz',hh⟩ := hg.direction hr' hne
  have hl := h.move hu hy hv (z := z) (by linarith [hr.2])
  have hf : gapAt u x p z ≤ F*r^2 := hz
  have hu' := (le_abs_self _).trans (abs_real_inner_le_norm (p-v) (y-x))
  rw [← dist_eq_norm y x] at hu'
  rw [dist_comm,dist_eq_norm]
  apply (mul_le_mul_iff_right₀ hr').mp
  linarith [mul_le_mul_of_nonneg_left hd hv'.le]

#print axioms Touch.variation

end NonLocalLib.Application.F4.ABP
