module

public import NonLocalLib.Application.F5StationarySlopes
public import NonLocalLib.Application.F5StationaryCork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, an elevated boundary point at every small scale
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

open NonLocalLib.Application.F5Density (Boundary)
variable {T : Space n →L[ℝ] Space n}

theorem on_axis (b : OrthonormalBasis (Fin n) ℝ X) [NeZero n] (p : X) :
    ∃ e : X, ‖e‖ = 1 ∧ p = ‖p‖ • e := by
  by_cases h : p = 0
  · exact ⟨b ⟨0,NeZero.pos n⟩,b.norm_eq_one _,by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  exact ⟨‖p‖⁻¹ • p,by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'],
    (smul_inv_smul₀ hp.ne' _).symm⟩

def separation (P η : ℝ) := (1-P)*(η/64)

theorem sep_pos (hP : P < 1) (hη : 0 < η) : 0 < separation P η :=
  mul_pos (sub_pos.mpr hP) (by positivity)

theorem sep_le (hP : 0 ≤ P) (hη : η ∈ Ioc (0:ℝ) 1) : separation P η ≤ η/64 :=
  mul_le_of_le_one_left (div_nonneg hη.1.le (by norm_num)) (by linarith)

theorem exterior_height (hx : Boundary x E)
    (hP : P ∈ Ico (0:ℝ) 1) (hu : ‖e‖ = 1)
    (hη : η ∈ Ioc (0:ℝ) 1) (hr : 0 < r) (hsmall : bendBound T * r < separation P η)
    (hy : y ∈ ball x (r/8)) (h : signedDistance E y ≤ test x (P • e) T y)
    (hd : η*(r/8)/2 ≤ signedDistance E y) :
    0 < P ∧ ∃ z ∈ frontier E, z ∈ ball x (r/4) ∧ separation P η * r ≤ height x e z := by
  have hh := h.trans (test_le _ _ (closedBall_subset_closedBall
    (show r/8 ≤ r by linarith) (ball_subset_closedBall hy)))
  rw [real_inner_smul_left] at hh
  change signedDistance E y ≤ P * height x e y + _ at hh
  have hb := mul_lt_mul_of_pos_right hsmall hr
  have hc := mul_le_mul_of_nonneg_right (sep_le hP.1 hη) hr.le
  have hpos := mul_pos hη.1 hr
  have hh' : η*r/32 < P * height x e y := by linarith
  have hpy : 0 < height x e y := pos_of_mul_pos_right (by linarith : 0 < P * height x e y) hP.1
  have hp := pos_of_mul_pos_left (by linarith : 0 < P * height x e y) hpy.le
  have hey := hh'.trans_le (mul_le_of_le_one_left hpy.le hP.2.le)
  have hsd : signedDistance E y < height x e y - separation P η * r := by
    unfold separation at hb ⊢
    linarith [mul_lt_mul_of_pos_left hey (sub_pos.mpr hP.2)]
  have hy' : y ∉ E := by
    intro he
    rw [signedDistance,ite_eq_left he] at hd
    linarith [infDist_nonneg (x := y) (s := frontier E)]
  rw [signedDistance,ite_eq_right hy'] at hsd
  obtain ⟨z,hz,hz'⟩ := (infDist_lt_iff ⟨x,boundary_frontier hx⟩).mp hsd
  have ha := (le_abs_self _).trans (height_bounds x y hu)
  rw [← dist_eq_norm] at ha
  refine ⟨hp,z,hz,mem_ball.mpr ?_,?_⟩
  · linarith [dist_triangle z y x,dist_comm y z,mem_ball.mp hy,
      mul_pos (sep_pos hP.2 hη.1) hr]
  linarith [height_diff x y z hu]

#print axioms exterior_height

end NonLocalLib.Application.F5.ClassicalArea
