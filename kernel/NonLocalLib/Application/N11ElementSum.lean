module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · From local matrix entries to a global quadrature bound

Ainsworth and Glusa, arXiv:1708.03912v1, Appendix B, proof of
Theorem 10. The count of trace edges is kept explicit. Area is
Euclidean area. The formula for the quadratic P1 mass is the one for
affine nodal elements, with omitted Dirichlet nodes set to zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Elements

open Finset Real

variable {ι τ ε : Type*}

def nodal (s : Finset ι) (u : ι → ℝ) := ∑ i ∈ s, u i ^ 2

def mass (a : ℝ) (s : Finset ι) (u : ι → ℝ) :=
  a * (nodal s u + (∑ i ∈ s, u i)^2) / 12

def block (s : Finset ι) (w : ι → ι → ℝ) (u v : ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, w i j * u i * v j

theorem nodal_pos (s : Finset ι) (u : ι → ℝ) : 0 ≤ nodal s u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mass_pos {a : ℝ} (ha : 0 ≤ a) (s : Finset ι) (u : ι → ℝ) :
    0 ≤ mass a s u := div_nonneg (mul_nonneg ha
      (add_nonneg (nodal_pos ..) (sq_nonneg _))) (by norm_num)

theorem mass_control {a : ℝ} (ha : 0 ≤ a) (s : Finset ι) (u : ι → ℝ) :
    a * nodal s u ≤ 12 * mass a s u := by
  unfold mass
  linarith only [mul_nonneg ha (sq_nonneg (∑ i ∈ s, u i))]

theorem mass_pair [DecidableEq ι] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s t : Finset ι) (u : ι → ℝ) :
    min a b * nodal (s ∪ t) u ≤ 12 * (mass a s u + mass b t u) := by
  have hu : nodal (s ∪ t) u ≤ nodal s u + nodal t u := by
    have he : nodal (s ∪ t) u + nodal (s ∩ t) u = nodal s u + nodal t u :=
      sum_union_inter
    exact (le_add_of_nonneg_right (nodal_pos _ _)).trans_eq he
  rw [mul_add]
  refine (mul_le_mul_of_nonneg_left hu (le_min ha hb)).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left ..) (nodal_pos ..)).trans
    (mass_control ha s u)) ((mul_le_mul_of_nonneg_right (min_le_right ..) (nodal_pos ..)).trans
    (mass_control hb t u))

theorem coefficient_bound (s : Finset ι) (u : ι → ℝ) {a U : ℝ}
    (ha : 0 ≤ a) (hu : a * nodal s u ≤ 12 * U) :
    √a * (∑ i ∈ s, |u i|) ≤ √(s.card:ℝ) * √12 * √U := by
  have h : ∑ i ∈ s, |u i| ≤ √(s.card:ℝ) * √(nodal s u) := by
    simpa [nodal,sq_abs] using sum_mul_le_sqrt_mul_sqrt s (fun _ => (1:ℝ)) (fun i => |u i|)
  refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans ?_
  rw [mul_left_comm,← sqrt_mul ha,mul_assoc,← sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) (sqrt_nonneg _)

theorem block_bound (s : Finset ι) (w : ι → ι → ℝ) (u v : ι → ℝ)
    {a U V B m : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hm : (s.card:ℝ) ≤ m)
    (hw : ∀ i ∈ s, ∀ j ∈ s, |w i j| ≤ B * a)
    (hu : a * nodal s u ≤ 12 * U) (hv : a * nodal s v ≤ 12 * V) :
    |block s w u v| ≤ (12 * m * B) * (√U * √V) := by
  have h := coefficient_bound s u ha hu
  have g := coefficient_bound s v ha hv
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, B * a * |u i| * |v j| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw i hi j hj)
        (abs_nonneg _)) (abs_nonneg _)
    _ = B * ((√a * (∑ i ∈ s, |u i|)) * (√a * ∑ j ∈ s, |v j|)) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      rw [mul_mul_mul_comm (√a),mul_self_sqrt ha]
      ring
    _ ≤ B * ((√(s.card:ℝ) * √12 * √U) * (√(s.card:ℝ) * √12 * √V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h g (by positivity) (by positivity)) hB
    _ = (12 * (s.card:ℝ) * B) * (√U * √V) := by
      rw [mul_mul_mul_comm (√(s.card:ℝ) * √12),mul_mul_mul_comm (√(s.card:ℝ)),
        mul_self_sqrt (by positivity),mul_self_sqrt (by norm_num)]
      ring
    _ ≤ _ := by gcongr

#print axioms mass_pair
#print axioms block_bound
end NonLocalLib.Application.N11.Elements
