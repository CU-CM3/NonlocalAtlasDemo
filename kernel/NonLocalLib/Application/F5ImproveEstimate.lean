module

public import NonLocalLib.Application.F5ImproveSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, two-sided approximation of height by its local mean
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

namespace Approx

variable (m : Approx b (ball 0 1) E)

theorem centered_error [NeZero n] (he : MeasurableSet E) (hrep : Representative (ball 0 1) E)
    (h₀ : (0:X) ∈ frontier E) (hu : ‖e‖ = 1) (hb : UnitBand E e ε)
    (hx : x ∈ frontier E) (hn : ‖x‖ ≤ 1/16)
    (harea : m.ratioArea x (1/4) ≤ flatCost e + δ) :
    |m.mean (axisHeight e) x (1/4) - flatCost e * ⟪e,x⟫| ≤ ε*δ := by
  have hr : (0:ℝ) < 1/4 := by norm_num
  have ho : closedBall x (1/4) ⊆ ball 0 1 :=
    (closedBall_subset_closedBall (by norm_num : (1/4:ℝ) ≤ 9/20)).trans
      (small_overlap (by linarith))
  have hv : ‖-e‖ = 1 := by simpa using hu
  have h₁ := m.mean_value he hrep hu hr ho hx (a:=ε) (by
    intro y hy hz
    rw [planeHeight]
    linarith [(abs_le.mp (hb _ (ho hy) hz)).1])
  have h₂ := m.mean_value he hrep hv hr ho hx (a:=ε) (by
    intro y hy hz
    rw [planeHeight,inner_neg_left]
    linarith [(abs_le.mp (hb _ (ho hy) hz)).2])
  rw [flatCost_eq hv hu,planeHeight,inner_neg_left] at h₂
  rw [planeHeight] at h₁
  have hs := m.mean_add (contDiff_const (c:=ε)) (plane_smooth₁ e 0) x hr
  have ht := m.mean_add (plane_smooth₁ (-e) ε) (plane_smooth₁ e 0) x hr
  have hsum : (fun _ => ε) + planeHeight e 0 = planeHeight e ε := by ext y; simp [planeHeight]
  have hsum' : planeHeight (-e) ε + planeHeight e 0 = fun _ => ε := by ext y; simp [planeHeight]
  rw [hsum,m.mean_const _ _ hr] at hs
  rw [hsum',m.mean_const _ _ hr] at ht
  rw [axisHeight,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left harea (hb.nn h₀)]

end Approx

#print axioms Approx.centered_error

end NonLocalLib.Application.F5.ClassicalArea
