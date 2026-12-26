module

public import NonLocalLib.Application.F5SlabCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, the flat comparison flux in opposite caps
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

theorem calibration_point (hM : 0 < M) (hb : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M)
    (hu : ‖e‖ = 1) (hr : 0 < r)
    (ht : TopFree E x e r δ) (hl : LowFull E x e r δ) (y : X) :
    outward x e r y ≤ E.indicator (fun z => fderiv ℝ (radial x r) z e) y +
      charge x e r δ M y := by
  have hn := charge_nn x e y δ hM hr
  by_cases hy : y ∈ closedBall x r
  · have hu' : |fderiv ℝ (radial x r) y e| ≤ 2*M/r :=
      ((fderiv ℝ (radial x r) y).le_opNorm e).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hu.le).trans (diff_radial_bound hM hb x y hr))
    have hs : fderiv ℝ (radial x r) y e =
        (r^2)⁻¹ * (2*height x e y) * (-speed x r y) := by
      rw [radial_deriv,height,real_inner_comm e (y-x)]
    rw [outward]
    by_cases h : y ∈ E
    · rw [indicator_of_mem h]
      refine max_le (le_add_of_nonneg_right hn) ?_
      rcases le_total (height x e y) 0 with h'|h'
      · rw [hs]
        exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
          (neg_nonpos.mpr (speed_nn _ _ _))) hn
      have hh : height x e y ≤ δ*r := le_of_not_gt fun hh => ht y hy hh h
      have hi : y ∈ belt x e r (3*δ) := ⟨hy,show |height x e y| ≤ 3*δ*r from abs_le.mpr
        ⟨by linarith,by linarith⟩⟩
      rw [charge,indicator_of_mem hi]
      linarith [(abs_le.mp hu').1]
    rw [indicator_of_notMem h,zero_add]
    refine max_le ?_ hn
    rcases le_total 0 (height x e y) with h'|h'
    · rw [hs]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (neg_nonpos.mpr (speed_nn _ _ _))).trans hn
    have hh : -(δ*r) ≤ height x e y := le_of_not_gt fun hh => h (hl y hy hh)
    have hi : y ∈ belt x e r (3*δ) := ⟨hy,show |height x e y| ≤ 3*δ*r from abs_le.mpr
      ⟨by linarith,by linarith⟩⟩
    rw [charge,indicator_of_mem hi]
    exact (abs_le.mp hu').2
  by_cases h : y ∈ E <;> simp [outward,h,diff_radial_out hr hy,hn]

#print axioms calibration_point

end NonLocalLib.Application.F5.ClassicalArea
