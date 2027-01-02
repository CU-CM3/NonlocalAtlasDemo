module

public import NonLocalLib.Application.N11ExteriorBall
public import NonLocalLib.Application.N11Ratio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — local exterior control summed over the mesh

The row contributions have bounded overlap even when the element sizes
differ by arbitrarily many levels. Summing their local bounds therefore
does not incur the cardinality factor of the critical embedding.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {ι : Type*} [Fintype ι] {t C K hmin h : ℝ} {φ : ι → Space d → ℝ}

theorem Patch.row_sum (m : Patch ι d) {u : Space d → ℝ}
    (hi : Integrable (loss t u) (volume.prod volume)) :
    (∑ i, ∫ x in m.cells i, row t u x) ≤ ((d+1:ℕ):ℝ) * energy t u := by
  have hj : Integrable (row t u) volume := hi.integral_prod_left
  let f := fun i => (m.cells i).indicator (row t u)
  have hf (i) (_ : i ∈ Finset.univ) : Integrable (f i) volume := hj.indicator (m.meas i)
  have he : (∫ x, row t u x) = energy t u := (integral_prod _ hi).symm
  simp_rw [← integral_indicator (m.meas _)]
  rw [← integral_finsetSum _ hf,← he,← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ hf) (hj.const_mul _) ?_
  filter_upwards [m.overlap] with x hx
  change (∑ i, (m.cells i).indicator (row t u) x) ≤ ((d+1:ℕ):ℝ)*row t u x
  rw [sum_indicator_eq_sum_filter Finset.univ (fun _ => row t u) m.cells
    (fun _ => x),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx)
    (integral_nonneg fun _ => loss_pos ..)

def collarFactor (d : ℕ) (t K : ℝ) :=
  nodalCost d 2 * outsideFactor d t K * ((d+1:ℕ):ℝ)

theorem collar_pos (d : ℕ) (t : ℝ) (hk : 0 < K) : 0 < collarFactor d t K :=
  mul_pos (mul_pos (by unfold nodalCost; positivity) (outside_pos _ _ hk)) (by positivity)

namespace Triangulation

variable (m : Triangulation φ t C hmin h)

/-- Geometric hypothesis, with no test fields or spectral data. A ball
of radius equal to the cell size lies outside the full triangulation,
at distance bounded in units of that same cell size. -/
def ExteriorAtScale (K : ℝ) : Prop :=
  ∀ i, ∀ x ∈ m.T (m.select i), ∃ z, ∀ y ∈ ball z (m.size (m.select i)),
    y ∉ m.body ∧ y ∈ ball x (K * m.size (m.select i))

def weightedMass (p : ℝ) (a : ι → ℝ) :=
  ∑ i, (a i)^2 * m.size (m.select i)^((d:ℝ)-p)

variable [NeZero d]

theorem exterior_weighted (ht : 0 < t) (h2 : t < 2) (hk : 0 < K)
    (hz : m.ExteriorAtScale K) (a : ι → ℝ) :
    volumeFactor d C * m.weightedMass t a ≤ collarFactor d t K * energy t (field φ a) := by
  have hi := (m.mesh.upper ht h2 a).1
  have hu := m.mesh.field_integrable (by norm_num : (0:ℝ) < 2) a
  have hnode (i) : volumeFactor d C * ((a i)^2 * m.size (m.select i)^((d:ℝ)-t)) ≤
      nodalCost d 2 * outsideFactor d t K * ∫ x in m.patchData.cells i, row t (field φ a) x := by
    apply exterior_node ht hk (m.cell_pos (m.select i)) (m.cell_volume _)
      (m.patchData.meas i) (m.patchData.finite i) _ hu hi (m.pos i)
      (fun x hx => ⟨m.patchData.midpoint i x hx,m.interpolates a i x hx⟩)
    intro x hx
    obtain ⟨z,hz⟩ := hz i x hx
    refine ⟨z,fun y hy => ⟨?_,(hz y hy).2⟩⟩
    simp only [field,fun j => m.outside j y (hz y hy).1,mul_zero,sum_const_zero]
  rw [weightedMass,mul_sum,collarFactor,mul_assoc]
  refine (sum_le_sum (fun i _ => hnode i)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (m.patchData.row_sum hi)
    (mul_nonneg (by unfold nodalCost; positivity) (outside_pos _ _ hk).le)

omit [NeZero d] in
theorem weight_min (hs : t < d) (a : Coeff ι) :
    hmin^((d:ℝ)-t) * ‖a‖^2 ≤ m.weightedMass t a := by
  rw [euclidean_sq,mul_sum,weightedMass]
  exact sum_le_sum fun i _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow m.first.le (m.bounds (m.select i)).1 (sub_nonneg.mpr hs.le)) (sq_nonneg _)

theorem weight_diagonal (ht : 0 < t) (hs : t < d) (h2 : t < 2) (a : ι → ℝ) :
    (∑ i, (a i)^2 * energy t (φ i)) ≤
      capCost d t (supportFactor d C) 1 * m.weightedMass t a := by
  rw [weightedMass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (capCost ..)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (m.mesh.diagonal ht h2 i).2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (m.rad_pos i).le (m.rad_le i) (sub_nonneg.mpr hs.le)) (cap_pos ..).le)

#print axioms exterior_weighted
#print axioms weight_diagonal

end Triangulation

end NonLocalLib.Application.N11.Critical
