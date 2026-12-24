module

public import NonLocalLib.Application.S12InterpolationExchange
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Zero-extended grid data and the support of the reconstruction

Only samples in the prescribed observation set are kept,
as in the convention following (29). Compactness of the
output support follows from the support of the published
shape functions. No boundary smoothness or measurability
of the observation set is needed for point sampling.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {Ω : Set (ι → ℝ)} {R H₀ : ℝ}

def reconstruct (h : ι → ℝ) (Ω : Set (ι → ℝ)) (u : ScalarMap ι) :=
  RK h (Ω.indicator u)

theorem reconstruct_bound (m : Mesh h Hmax)
    (b : ∀ x ∈ Ω, |u x| ≤ B) (hb : 0 ≤ B) :
    BoundedBy (reconstruct h Ω u) B := by
  have a : BoundedBy (Ω.indicator u) B := by
    intro x
    by_cases e : x ∈ Ω
    · rw [indicator_of_mem e]
      exact b x e
    rw [indicator_of_notMem e,abs_zero]
    exact hb
  rw [reconstruct,← tensor_RK m.pos]
  exact tensor_stable h a _

theorem neighbor_distance (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    {k : ι → ℤ} (z : k ∈ rectangle h x) : ‖x-lattice h k‖ ≤ 2*H₀ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have t := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp z i)
  let r := k i-knot (h i) (x i)
  have b : (r:ℝ) ∈ Icc (-1:ℝ) 2 := by
    have c : -1 ≤ r ∧ r ≤ 2 := by unfold r;omega
    exact ⟨by exact_mod_cast c.1,by exact_mod_cast c.2⟩
  have e : atNode (h i) (x i) r = lattice h k i := by
    simp [atNode,lattice,r]
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm,← e]
  exact (node_dist (x := x i) (m.pos i) b).trans
    (mul_le_mul_of_nonneg_left ((m.upper i).trans le) (by norm_num))

theorem reconstruct_zero (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (outside : x ∉ Metric.closedBall (0 : ι → ℝ) (R+2*H₀)) :
    reconstruct h Ω u x = 0 := by
  rw [reconstruct,RK_finite m]
  apply Finset.sum_eq_zero
  intro k hk
  have out : lattice h k ∉ Ω := by
    intro e
    apply outside
    rw [Metric.mem_closedBall,dist_zero_right]
    have a := add_le_add (neighbor_distance m le hp hk) (bounded _ e)
    rw [add_comm (2*H₀)] at a
    have n := norm_add_le (x-lattice h k) (lattice h k)
    rw [sub_add_cancel] at n
    exact n.trans a
  rw [indicator_of_notMem out,mul_zero]

theorem phi_measurable : Measurable phi := by
  unfold phi
  apply Measurable.ite
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · fun_prop
  apply Measurable.ite
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · fun_prop
  exact measurable_const

omit [DecidableEq ι] in
theorem RK_measurable (h : ι → ℝ) (u : ScalarMap ι) : Measurable (RK h u) := by
  unfold RK
  apply Measurable.tsum
  intro k
  apply Measurable.mul _ measurable_const
  unfold shape
  apply Finset.measurable_prod
  intro i _
  apply phi_measurable.comp
  fun_prop

#print axioms reconstruct_zero
#print axioms RK_measurable

end NonLocalLib.Application.S12.Interpolation
