module
public import NonLocalLib.Kernel.CriticalSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unit sphere has the identity as unit normal
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem short_secants (x : E) {y z : E} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    |⟪x,y-z⟫| ≤ ((dist x y + dist x z)/2) * dist y z := by
  have hi : ⟪(x-y)+(x-z),y-z⟫ = 2 * ⟪x,y-z⟫ := by
    simp only [inner_add_left,inner_sub_left,inner_sub_right,
      real_inner_self_eq_norm_sq,hy,hz,real_inner_comm y z]
    ring
  have hh := abs_real_inner_le_norm ((x-y)+(x-z)) (y-z)
  rw [hi,abs_mul,abs_of_pos (zero_lt_two : (0:ℝ)<2)] at hh
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_right (norm_add_le (x-y) (x-z)) (norm_nonneg (y-z))]

omit [FiniteDimensional ℝ E] in
theorem unit_tangent : Tangent (sphere (0:E) 1) id := by
  refine ⟨isClosed_sphere.measurableSet,fun _ hx => mem_sphere_zero_iff_norm.mp hx,
    continuousOn_id,?_⟩
  intro x hx δ hd
  refine ⟨ball x δ,isOpen_ball,mem_ball_self hd,?_⟩
  intro y hy z hz
  refine (short_secants x (mem_sphere_zero_iff_norm.mp hy.2)
    (mem_sphere_zero_iff_norm.mp hz.2)).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  have hy' : dist x y < δ := (dist_comm x y).trans_lt hy.1
  have hz' : dist x z < δ := (dist_comm x z).trans_lt hz.1
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem meeting_sphere (he : ‖e‖ = 1) (z : Screen e) (t : ℝ) :
    t ∈ chord (sphere (0:E) 1) e z ↔ ‖z‖^2 + t^2 = 1 := by
  rw [chord,mem_preimage,mem_sphere_zero_iff_norm,← squared_distance he]
  constructor
  · intro h; rw [h,one_pow]
  intro h
  nlinarith [norm_nonneg (point e z t)]

#print axioms short_secants
#print axioms unit_tangent
#print axioms meeting_sphere

end NonLocalLib.Kernel.Slicing
