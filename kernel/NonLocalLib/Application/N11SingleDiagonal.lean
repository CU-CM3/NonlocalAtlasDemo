module

public import NonLocalLib.Application.N11RatioAttained
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — a lower bound on one diagonal entry without a node-count factor

Apply the critical estimate to a single interpolated coordinate. There
is no concave sum over nodes in this argument.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Mesh

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] {t b A L hmin h : ℝ}
  {φ : ι → Space d → ℝ} (m : Mesh φ t b A L hmin h)

include m

theorem single_diagonal (ht : 0 < t) (hs : t < d) (h2 : t < 2) (i : ι) :
    b^(1-t/d)*hmin^((d:ℝ)-t) ≤ meshCost d t * energy t (φ i) := by
  obtain ⟨ha,hp,_⟩ := power_info ht hs
  let v : Coeff ι := EuclideanSpace.single i 1
  have he : field φ v = φ i := by
    ext x
    simp [field,v,EuclideanSpace.single,PiLp.single_apply]
  have hi := m.field_integrable hp v
  have hj := m.patch.power_sum hp hi (m.affine v)
  have hh : volume.real (m.patch.cells i) ≤
      ∑ j, volume.real (m.patch.cells j) * |v j|^(power d t) := by
    simpa only [show v i = 1 by simp [v,EuclideanSpace.single],abs_one,one_rpow,mul_one]
      using single_le_sum (f:=fun j => volume.real (m.patch.cells j) * |v j|^(power d t))
        (fun _ _ => by positivity) (mem_univ i)
  rw [he] at hj hi
  have hb := m.pos
  have hl := m.first
  have hd := ht.trans hs
  have g := rpow_le_rpow (by positivity) ((m.minVolume i).trans (hh.trans hj)) ha.le
  rw [mul_rpow hb.le (by positivity),← rpow_natCast_mul hl.le,
    show (d:ℝ)*(1-t/d)=d-t by field_simp,
    mul_rpow (by unfold nodalCost; positivity) (moment_pos ..)] at g
  refine g.trans ?_
  rw [meshCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (critical_norm ht hs hi (m.diagonal ht h2 i).1)
    (by unfold nodalCost; positivity)

theorem sum_diagonal (ht : 0 < t) (hs : t < d) (h2 : t < 2) (v : Coeff ι) :
    b^(1-t/d)*hmin^((d:ℝ)-t)*‖v‖^2 ≤ meshCost d t * ∑ i, (v i)^2 * energy t (φ i) := by
  rw [euclidean_sq,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (meshCost ..)]
  exact (mul_le_mul_of_nonneg_left (m.single_diagonal ht hs h2 i)
    (sq_nonneg (v i))).trans' (mul_comm ..).le

#print axioms single_diagonal
#print axioms sum_diagonal

end NonLocalLib.Application.N11.Critical.Mesh
