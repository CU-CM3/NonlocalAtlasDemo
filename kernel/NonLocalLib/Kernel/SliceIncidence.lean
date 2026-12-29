module
public import NonLocalLib.Kernel.SliceFrame
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intersection with a transverse affine hyperplane
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K : Set E}

variable {n : E} {a : ℝ}

def lift (n : E) (a : ℝ) (w : Screen n) := point n w a

/-- Along e, meet the plane with unit normal n at signed height a.
A transverse direction is required by the incidence lemmas. -/
def hit (e n : E) (a : ℝ) (x : E) := x + ((a - ⟪n,x⟫)/⟪n,e⟫) • e

theorem inner_point (e n : E) (z : Screen e) (t : ℝ) :
    ⟪n,point e z t⟫ = ⟪n,z.val⟫ + t*⟪n,e⟫ := by
  rw [point,inner_add_right,real_inner_smul_right]

theorem height (hn : ‖n‖ = 1) (w : Screen n) (t : ℝ) :
    ⟪n,point n w t⟫ = t := by
  rw [inner_point,Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property,
    real_inner_self_eq_norm_sq,hn]
  ring

theorem hit_level (h : ⟪n,e⟫ ≠ 0) (a : ℝ) (x : E) :
    ⟪n,hit e n a x⟫ = a := by
  rw [hit,inner_add_right,real_inner_smul_right,div_mul_cancel₀ _ h]
  ring

theorem hit_line (h : ⟪n,e⟫ ≠ 0) (a : ℝ) (z : Screen e) (t : ℝ) :
    hit e n a (point e z t) = hit e n a z.val := by
  rw [hit,hit,inner_point,point,add_assoc,← add_smul]
  congr 2
  field_simp
  ring

theorem unique_hit (h : ⟪n,e⟫ ≠ 0) (z : Screen e) {t : ℝ}
    (ht : ⟪n,point e z t⟫ = a) :
    hit e n a z.val = point e z t := by
  rw [← hit_line h a z t,hit,ht,sub_self,zero_div,zero_smul,add_zero]

def displacement (hn : ‖n‖ = 1) (h : ⟪n,e⟫ ≠ 0) (a t : ℝ) : Screen n :=
  ⟨(t-a) • n + ((a-t)/⟪n,e⟫) • e,by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,
      div_mul_cancel₀ _ h]
    ring⟩

theorem hit_normal (hn : ‖n‖ = 1) (h : ⟪n,e⟫ ≠ 0) (a : ℝ) (w : Screen n) (t : ℝ) :
    hit e n a (point n w t) = lift n a (w + displacement hn h a t) := by
  rw [hit,height hn,lift,point,point,Submodule.coe_add,displacement]
  simp only [sub_smul]
  abel

theorem cont_hit (e n : E) (a : ℝ) : Continuous (hit e n a) := by
  unfold hit
  fun_prop

theorem cont_lift (n : E) (a : ℝ) : Continuous (lift n a) := by
  unfold lift point
  fun_prop

#print axioms inner_point
#print axioms height
#print axioms hit_level
#print axioms hit_line
#print axioms unique_hit
#print axioms hit_normal
#print axioms cont_hit
#print axioms cont_lift

end NonLocalLib.Kernel.Slicing
