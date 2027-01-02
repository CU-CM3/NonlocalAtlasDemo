module

public import NonLocalLib.Application.N11InteriorTest
public import NonLocalLib.Application.N11InteriorBump
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — counting active nodes and measuring the test

First integrate the covering functions on the plateau. Every contributing
hat there has coefficient one. For the opposite count, integrate the
overlap of one selected incident cell per degree of freedom.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {ι : Type*} [Fintype ι] {t C hmin h R : ℝ} {φ : ι → Space d → ℝ}
  (m : Triangulation φ t C hmin h) {z : Space d}

theorem cover_plateau (hr : 0 < R) (hh : h ≤ R) (hu : Reproduces φ z R)
    {x : Space d} (hx : x ∈ ball z R) :
    1 ≤ ∑ i, (m.sample z R i)^2 * (m.hat i).cover x := by
  have he := hu x (ball_subset_ball (by linarith) hx)
  conv_lhs => rw [← he]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : φ i x = 0
  · rw [hi]
    exact mul_nonneg (sq_nonneg _) ((m.hat i).cover_nn x)
  have hx' : x ∈ (m.hat i).region := m.supported hi
  rw [m.unit_sample hr hh hx hi,one_pow,one_mul,Hat.cover,indicator_of_mem hx']
  exact (m.range i x).2

theorem sample_mass (hr : 0 < R) (hh : h ≤ R) (hu : Reproduces φ z R) :
    R^(d:ℝ)*ballSize d ≤ supportFactor d C * h^d * ‖m.sample z R‖^2 := by
  let f i := fun x => (m.sample z R i)^2 * (m.hat i).cover x
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (f i) volume :=
    (m.hat i).cover_integrable.const_mul _
  have hi' := integrable_finsetSum _ hi
  have hw := setIntegral_mono_on (f:=fun _ => (1:ℝ))
    (integrableOn_const measure_ball_lt_top.ne) hi'.integrableOn
    measurableSet_ball (fun _ hx => m.cover_plateau hr hh hu hx)
  have he := hw.trans (setIntegral_le_integral hi' (Eventually.of_forall fun x =>
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ((m.hat i).cover_nn x)))
  rw [setIntegral_const,smul_eq_mul,mul_one,ball_scale z hr,integral_finsetSum _ hi] at he
  apply he.trans
  rw [euclidean_sq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold f
  rw [integral_const_mul,Hat.cover_mass,mul_comm (supportFactor d C * h^d)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (m.hat i).support_size.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (m.rad_pos i).le
    ((m.rad_le i).trans (m.bounds _).2) d) (m.hat i).size.le

theorem mesh_count [NeZero d] :
    (Fintype.card ι:ℝ) * (volumeFactor d C * hmin^d) ≤
      ((d+1:ℕ):ℝ) * volume.real m.body := by
  let S := m.patchData.cells
  have hb : IsCompact m.body := isCompact_iUnion m.compact
  let f := m.body.indicator fun _ => (1:ℝ)
  have hi : Integrable f volume :=
    (integrableOn_const hb.measure_lt_top.ne).integrable_indicator hb.measurableSet
  have hf : (fun x => |f x|^(1:ℝ)) = f := by
    ext x
    simp only [rpow_one,abs_of_nonneg (show 0 ≤ f x from indicator_nonneg
      (fun _ _ => zero_le_one) _)]
  have hfi : Integrable (fun x => |f x|^(1:ℝ)) volume := by rwa [hf]
  have g := patch_sum S (d+1) m.patchData.meas m.patchData.overlap hfi
  rw [moment,hf,show (∫ x, f x) = volume.real m.body by
    unfold f; rw [integral_indicator_const _ hb.measurableSet,smul_eq_mul,mul_one]] at g
  apply le_trans _ g
  rw [← card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine sum_le_sum fun i _ => ?_
  apply (m.mesh.minVolume i).trans
  rw [← mul_one (volume.real _),← smul_eq_mul,← setIntegral_const]
  refine le_of_eq (setIntegral_congr_fun (m.patchData.meas i) fun x hx => ?_)
  have hx' : x ∈ m.body := mem_iUnion.mpr ⟨m.select i,hx⟩
  exact (indicator_of_mem hx' (fun _ => (1:ℝ))).symm

#print axioms sample_mass
#print axioms mesh_count

end NonLocalLib.Application.N11.Critical.Triangulation
