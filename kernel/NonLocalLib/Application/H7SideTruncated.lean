module

public import NonLocalLib.Application.H7SideAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponential strip covers both rays and the full connecting arc
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}
variable {j : ℝ}
variable {θ φ R : ℝ}
open NonLocalLib.Application.H9Continue

structure Path (t R θ r φ : ℝ) : Prop where
  radius : t⁻¹ ≤ r
  cutoff : r ≤ R
  angle : |φ| ≤ θ
  height : r*|sin φ| ≤ R*sin θ

theorem ray_angle (h : 0 ≤ θ) (e : φ = θ ∨ φ = -θ) : |φ| ≤ θ := by
  rcases e with rfl | rfl <;> simp [abs_of_nonneg h]

theorem ray_path (s : Sector τ t⁻¹ R θ) (a : t⁻¹ ≤ r) (b : r ≤ R)
    (e : φ = θ ∨ φ = -θ) : Path t R θ r φ := by
  have h := (pi_div_two_pos.trans s.angle).le
  have hn := sin_nonneg_of_nonneg_of_le_pi h s.limit.le
  refine ⟨a,b,ray_angle h e,?_⟩
  rcases e with e|e <;> rw [e] <;> simpa [abs_of_nonneg hn] using mul_le_mul_of_nonneg_right b hn

theorem arc_path (s : Sector τ t⁻¹ R θ) (h : φ ∈ Icc (-θ) θ) : Path t R θ t⁻¹ φ :=
  ⟨le_rfl,s.ray,abs_le.mpr h,(mul_le_of_le_one_right s.radius.le (abs_sin_le_one _)).trans s.arc⟩

theorem Narrow.strip (g : Narrow K d θ) (s : Sector τ t⁻¹ R θ) (p : Path t R θ r φ) :
    ∃ j, Strip ((τ:ℂ)*point r φ) d j := by
  have hr := s.radius.trans_le p.radius
  have ht := s.step
  have h := mul_pos ht hr
  rw [point_scale]
  have b := p.angle
  rw [← arg_on_ray h (b.trans_lt g.limit)] at b
  obtain ⟨j,e,f⟩ := g.cone b
  refine ⟨j,e,f,?_,?_,?_⟩
  · rw [← Complex.norm_mul_sin_arg,point_norm h.le,arg_on_ray h (p.angle.trans_lt g.limit),
      abs_mul,abs_of_pos h,mul_assoc]
    exact (mul_le_mul_of_nonneg_left p.height ht.le).trans_eq s.cutoff
  · rw [point_norm h.le]
    have a := mul_le_mul_of_nonneg_left p.cutoff ht.le
    have l := s.radius.trans_le s.ray
    linarith [mul_le_mul_of_nonneg_left g.height (mul_pos ht l).le,s.cutoff]
  · exact norm_ne_zero_iff.mp (by rw [point_norm h.le];exact h.ne')

end NonLocalLib.Application.H7.OneSided
