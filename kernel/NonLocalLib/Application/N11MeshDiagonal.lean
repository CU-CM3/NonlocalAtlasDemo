module

public import NonLocalLib.Application.N11MeshEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Nodal self energies and the scaled Rayleigh quotient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Mesh

open MeasureTheory Real Filter Finset
open scoped Classical RealInnerProductSpace

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
  {t b A L hmin h c : ℝ} {φ : ι → Space d → ℝ}
  (m : Mesh φ t b A L hmin h)

include m

theorem entries_positive (ht : 0 < t) (hs : t < d) (h2 : t < 2) (hc : 0 < c) (i : ι) :
    0 < entry t c φ i i := by
  let v : Coeff ι := EuclideanSpace.single i 1
  have he : field φ v = φ i := by
    ext x
    simp [field,v,EuclideanSpace.single,PiLp.single_apply]
  have hn : v ≠ 0 := by
    intro hz
    have eq := congrArg (fun w : Coeff ι => w i) hz
    simp [v,EuclideanSpace.single] at eq
  have hp := norm_pos_iff.mpr hn
  have hb := m.pos
  have hh := m.first
  have hl := m.lower_unweighted ht hs h2 v
  rw [he] at hl
  rw [entry_self]
  refine mul_pos hc (lt_of_not_ge fun hneg => ?_)
  have hg := mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ (Fintype.card ι:ℝ)^(t/d))
    (mul_nonpos_of_nonneg_of_nonpos (meshCost_pos d t).le hneg)
  exact not_lt_of_ge (hl.trans hg) (by positivity)

theorem diagonal_by_weight (ht : 0 < t) (hs : t < d) (h2 : t < 2) (i : ι) :
    b^(1-t/d) * energy t (φ i) ≤ capCost d t A L * m.patch.weight t i := by
  have hb := m.pos
  have hr := (m.hat i).radius
  have hd := ht.trans hs
  have hv := rpow_le_rpow (by positivity) (m.localVolume i) (power_info ht hs).1.le
  rw [mul_rpow hb.le (by positivity),← rpow_natCast_mul hr.le,
    show (d:ℝ)*(1-t/d)=d-t by field_simp] at hv
  refine (mul_le_mul_of_nonneg_left (m.diagonal ht h2 i).2 (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv (cap_pos ..).le

theorem weighted_diagonal (ht : 0 < t) (hs : t < d) (h2 : t < 2) (a : ι → ℝ) :
    b^(1-t/d) * (∑ i, (a i)^2 * energy t (φ i)) ≤
      capCost d t A L * ((Fintype.card ι:ℝ)^(t/d) * (meshCost d t * energy t (field φ a))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.lower ht hs h2 a) (cap_pos ..).le)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm,mul_comm (m.patch.weight t i),mul_left_comm (capCost ..)]
  exact mul_le_mul_of_nonneg_left (m.diagonal_by_weight ht hs h2 i) (sq_nonneg _)

theorem scaled_norm (ht : 0 < t) (hs : t < d) (h2 : t < 2) (hc : 0 < c) (v : Coeff ι) :
    c * (∑ i, (inverseRoot t c φ v i)^2 * energy t (φ i)) = ‖v‖^2 := by
  refine Eq.trans ?_ (diagonal_identity (m.entries_positive ht hs h2 hc) v)
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [entry_self,mul_left_comm]

theorem unweighted_upper (ht : 0 < t) (hs : t < d) (h2 : t < 2) (a : Coeff ι) :
    energy t (field φ a) ≤
      (2*((d:ℝ)+1)) * (capCost d t A L * h^((d:ℝ)-t)) * ‖a‖^2 := by
  rw [euclidean_sq,mul_assoc]
  refine (m.upper ht h2 a).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm ((a i)^2)]
  exact mul_le_mul_of_nonneg_right ((m.diagonal ht h2 i).2.trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (m.hat i).radius.le (m.largest i)
      (sub_nonneg.mpr hs.le)) (cap_pos ..).le)) (sq_nonneg _)

#print axioms entries_positive
#print axioms weighted_diagonal
#print axioms unweighted_upper

end NonLocalLib.Application.N11.Critical.Mesh
