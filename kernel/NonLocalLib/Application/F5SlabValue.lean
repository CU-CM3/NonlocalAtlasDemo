module

public import NonLocalLib.Application.F5SlabSharp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, the affine mean value lower bound at every interface point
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

variable {K G I : Set (Space n)}
open NonLocalLib.Application.F5Density (Boundary)

theorem flat_positive (hu : ‖e‖ = 1) : 0 < flatCost e := by
  have hc : Continuous (outward 0 e 1) :=
    (((radial_weight (0:X) one_pos).smooth.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).max continuous_const
  let y := (-1/2:ℝ) • e
  refine integral_pos_of_integrable_nonneg_ne_zero (x:=y) hc (cost_integrable _ _ one_pos)
    (fun z => le_max_right _ _) ?_
  have hy : y ∈ closedBall (0:X) (1/2) := by
    simp [y,norm_smul,hu]
  rw [outward_eq,speed_in one_pos hy,height,sub_zero,show y = (-1/2:ℝ) • e from rfl,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  norm_num

theorem height_lipschitz (hu : ‖e‖ = 1) (a : ℝ) (x y : X) :
    planeHeight e a x - planeHeight e a y ≤ dist x y := by
  simpa [planeHeight,height] using height_diff (0:X) x y hu

theorem Approx.mean_value [NeZero n] (m : Approx b Ω E)
    (he : MeasurableSet E) (hrep : Representative Ω E) (hu : ‖e‖ = 1)
    (hr : 0 < r) (ho : closedBall x r ⊆ Ω) (hx : x ∈ frontier E)
    (hp : ∀ y ∈ closedBall x r, y ∈ frontier E → 0 ≤ planeHeight e a y) :
    planeHeight e a x * flatCost e ≤ m.mean (planeHeight e a) x r := by
  let H := planeHeight e a
  have hP := flat_positive hu
  by_contra! h
  have hδ := div_pos (sub_pos.mpr h) hP
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr hδ)
  have hs₁ := (lt_min_iff.mp hs').1
  have hs₂ := (lt_div_iff₀ hP).mp (lt_min_iff.mp hs').2
  let c := max (H x-s) 0
  have hc : 0 ≤ c := le_max_right _ _
  have hh : c * m.ratioArea x s ≤ m.mean H x s := by
    rw [← m.mean_const c x hs,mean,mean]
    apply div_le_div_of_nonneg_right _ (pow_pos hs _).le
    apply mul_le_mul_of_nonneg_left _ hs.le
    refine m.mono_edge he (isCompact_closedBall x s)
      (mark_r (contDiff_const (c:=c)) x hs) (mark_r (plane_smooth₁ _ _) x hs) ?_ ?_
    · intro y hy
      simp [marked,radial_out hs hy]
    intro y hy hy'
    have hh : H x - H y ≤ dist x y := height_lipschitz hu a x y
    have hz : 0 ≤ H y := hp _ (closedBall_subset_closedBall hs₁.le hy) hy'
    exact mul_le_mul_of_nonneg_right
      (max_le (by linarith [mem_closedBall.mp hy,dist_comm y x]) hz) (radial_nn _ _ _)
  have hi := m.sharp_lower he hrep hu hs ((closedBall_subset_closedBall hs₁.le).trans ho) hx
  have hq : (H x - s) * flatCost e ≤ m.mean H x r :=
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le).trans
      (mul_le_mul_of_nonneg_left hi hc)).trans (hh.trans (m.mean_mono he hs hs₁.le ho hp))
  unfold H at hq
  linarith

#print axioms Approx.mean_value

end NonLocalLib.Application.F5.ClassicalArea
