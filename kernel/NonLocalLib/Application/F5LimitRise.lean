module

public import NonLocalLib.Application.F5LimitAnchor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity of the penalized height along short vertical segments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

theorem inside_move (hx : dist q x < r/8) (hz : ‖z‖ < r/4) :
    ‖q+z-x‖ < r/2 := by
  rw [dist_eq_norm] at hx
  rw [show q+z-x=q-x+z by abel]
  linarith [norm_add_le (q-x) z,norm_nonneg z]

theorem vertical_move (hy : ‖y-x‖ < r/2) (hv : ‖e‖ = 1) (hb : b ∈ Icc (0:ℝ) (r/2)) :
    ‖y+b • e-x‖ ≤ r ∧ ‖y+b • e-x‖^2 - ‖y-x‖^2 ≤ 2*r*b := by
  have hn : ‖y+b • e-x‖ ≤ ‖y-x‖ + b := by
    rw [show y+b • e-x=y-x+b • e by abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hb.1,hv,mul_one]
  have hl : ‖y+b • e-x‖ ≤ r := by linarith [hb.2]
  refine ⟨hl,?_⟩
  have h1 := mul_le_mul_of_nonneg_right (show ‖y+b • e-x‖ - ‖y-x‖ ≤ b by linarith)
    (add_nonneg (norm_nonneg (y+b • e-x)) (norm_nonneg (y-x)))
  have h2 := mul_le_mul_of_nonneg_left (show ‖y+b • e-x‖ + ‖y-x‖ ≤ 2*r by
    linarith [norm_nonneg (y-x)]) hb.1
  linarith

theorem rises (hy : ‖y-x‖ < r/2) (hv : ‖e‖=1) (hb : b ∈ Icc (0:ℝ) (r/2))
    (hB : 0 < B) (hm : amplitude α j * (‖w‖+4*B*r) < 1) :
    adjusted (height e α j) x w B y ≤ adjusted (height e α j) x w B (y+b • e) := by
  have hl : ⟪w,e⟫ ≤ ‖w‖ := by
    exact (le_abs_self _).trans (by simpa [hv,Real.norm_eq_abs] using
      (norm_inner_le_norm w e (𝕜:=ℝ)))
  have hu : b*(‖w‖+4*B*r) ≤ b / amplitude α j := by
    rw [le_div_iff₀ (amp_pos _ _)]
    linarith [mul_le_mul_of_nonneg_left hm.le hb.1]
  have hd := (vertical_move hy hv hb).2
  have hq := mul_le_mul_of_nonneg_left hd hB.le
  unfold adjusted
  rw [along_height hv,inner_sub_right w (y+b • e),inner_add_right,real_inner_smul_right,
    inner_sub_right]
  linarith [mul_le_mul_of_nonneg_left hl hb.1]

end NonLocalLib.Application.F5.Passage
