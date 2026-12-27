module

public import NonLocalLib.Application.N4MeshNodal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise error and oscillation from barycentric weights
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

namespace Grid

variable (M : Grid Ω R h)


theorem val_range (hK : K ∈ M.cells) (hx : x ∈ K) {c : ℝ}
    (hf : ∀ a ∈ K, |c-f a| ≤ A) : |c-M.val f x| ≤ A := by
  have he : c-M.val f x = ∑ a ∈ M.nodes, M.coord a x * (c-f a) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,M.unity K hK _ hx,one_mul]
    rfl
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ M.nodes, M.coord a x * A := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hn := M.nonneg K hK _ hx a ha
      rw [abs_mul,abs_of_nonneg hn]
      by_cases hw : M.coord a x = 0
      · rw [hw,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hf a (M.local_nodes K hK _ hx a ha hw)) hn
    _ = A := by rw [← Finset.sum_mul,M.unity K hK _ hx,one_mul]

theorem lin_dist (hi : cthickening h (tsupport f) ⊆ Ω)
    (hK : K ∈ M.cells) (hf : Regular L B f) (hx : x ∈ K) (hy : y ∈ K) :
    |f x-M.lin f y| ≤ L*M.w K := by
  rw [M.lin_value hi hK hy]
  apply M.val_range hK hy
  intro a ha
  exact (hf.lip _ _).trans (mul_le_mul_of_nonneg_left (M.diam K hK _ hx _ ha) hf.nn)

theorem lin_oscillation (hi : cthickening h (tsupport f) ⊆ Ω)
    (hK : K ∈ M.cells) (hf : Regular L B f) (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K) :
    |M.lin f x-M.lin f y| ≤ (2*L*R)*M.r K := by
  refine (abs_sub_le _ (f x) _).trans ?_
  rw [abs_sub_comm (M.lin f x)]
  linarith only [M.lin_dist hi hK hf hx hx,M.lin_dist hi hK hf hx hy,
    mul_le_mul_of_nonneg_left (M.regular K hK) hf.nn]

end Grid

end NonLocalLib.Application.N4.Conforming
