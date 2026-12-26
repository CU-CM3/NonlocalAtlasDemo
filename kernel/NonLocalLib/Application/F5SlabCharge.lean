module

public import NonLocalLib.Application.F5SlabClipped
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, estimating the boundary layer in a thin slab
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def charge (x e : X) (r δ M : ℝ) :=
  (belt x e r (3*δ)).indicator (fun _ => 2*M/r)

theorem charge_int (x e : X) (r δ M : ℝ) : Integrable (charge x e r δ M) :=
  (integrableOn_const (belt_fin _ _ _ _)).integrable_indicator (belt_meas _ _ _ _)

theorem charge_nn (x e y : X) (δ : ℝ) (hM : 0 < M) (hr : 0 < r) :
    0 ≤ charge x e r δ M y := indicator_nonneg (fun _ _ => by positivity) _

theorem charge_bound (hM : 0 < M) (hb : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M)
    (hd : 0 < δ) (hr : 0 < r) (ht : TopFree E x e r δ) (hy : y ∈ E) :
    screen x e (δ*r) y * ‖fderiv ℝ (radial x r) y‖ ≤ charge x e r δ M y := by
  by_cases hy' : y ∈ closedBall x r
  · by_cases hz : height x e y ≤ -(3*(δ*r))
    · rw [screen_low (mul_pos hd hr) hz,zero_mul]
      exact charge_nn _ _ _ _ hM hr
    have hh : height x e y ≤ δ*r := le_of_not_gt fun h => ht y hy' h hy
    have hh' : y ∈ belt x e r (3*δ) := ⟨hy',show |height x e y| ≤ 3*δ*r from abs_le.mpr
      ⟨by linarith,by linarith [mul_pos hd hr]⟩⟩
    rw [charge,indicator_of_mem hh']
    exact (mul_le_of_le_one_left (norm_nonneg _) (screen_range _ _ _ _).2).trans
      (diff_radial_bound hM hb _ _ hr)
  rw [diff_radial_out hr hy',norm_zero,mul_zero]
  exact charge_nn _ _ _ _ hM hr

theorem clip_point (hM : 0 < M) (hb : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M)
    (hu : ‖e‖ = 1) (hd : 0 < δ) (hr : 0 < r) (ht : TopFree E x e r δ) (y : X) :
    E.indicator (fun z => ‖fderiv ℝ (clipped x e r δ) z‖) y ≤
      charge x e r δ M y + (fderiv ℝ (clipped x e r δ) y e + outward x (-e) r y) := by
  have hq : 0 ≤ screen x e (δ*r) y * fderiv ℝ (radial x r) y e + outward x (-e) r y := by
    rw [outward,map_neg]
    have hh := screen_range x e y (δ*r)
    rcases le_total 0 (fderiv ℝ (radial x r) y e) with h|h
    · exact add_nonneg (mul_nonneg hh.1 h) (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left hh.2 (neg_nonneg.mpr h),
      le_max_left (-fderiv ℝ (radial x r) y e) 0]
  rw [clipped_deriv _ _ _ _ _ hr,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    linarith [clipped_norm hu x y hd hr,charge_bound hM hb hd hr ht hy]
  rw [indicator_of_notMem hy]
  linarith [charge_nn x e y δ hM hr,
    mul_nonneg (incline_nn x e y (mul_pos hd hr)) (radial_nn x y r)]

end NonLocalLib.Application.F5.ClassicalArea
