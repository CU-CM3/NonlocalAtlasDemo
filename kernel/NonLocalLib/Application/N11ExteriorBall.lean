module

public import NonLocalLib.Application.N11PatchBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — a local lower bound from exterior balls

A cell near the exterior sees a reservoir of zero values at its own
length scale. Integrating the zero extension there controls its mass
directly. This argument introduces no power of the number of vertices.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {t K R b a : ℝ} {u : Space d → ℝ} {S : Set (Space d)}

/-- A full exterior ball at distance at most K times its radius. -/
def SeesZero (u : Space d → ℝ) (x : Space d) (R K : ℝ) :=
  ∃ z, ∀ y ∈ ball z R, u y = 0 ∧ y ∈ ball x (K*R)

def outsideFactor (d : ℕ) (t K : ℝ) := K^((d:ℝ)+t) / ballSize d

theorem outside_pos (d : ℕ) (t : ℝ) (hk : 0 < K) : 0 < outsideFactor d t K :=
  div_pos (rpow_pos_of_pos hk _) (ball_pos _)

theorem exterior_row (ht : 0 < t) (hk : 0 < K) (hr : 0 < R)
    {x : Space d} (hz : SeesZero u x R K)
    (hi : Integrable (fun y => loss t u (x,y)) volume) :
    |u x| ^ (2:ℝ) ≤ outsideFactor d t K * R^t * row t u x := by
  obtain ⟨z,hz⟩ := hz
  let q := (K*R)^((d:ℝ)+t)
  have hq : 0 < q := by unfold q; positivity
  have hu (y) (hy : y ∈ ball z R) : |u x| ^ (2:ℝ) ≤ q * loss t u (x,y) := by
    have h := jump_control (u:=u) ht (mul_pos hk hr) x y (hz y hy).2
    rwa [(hz y hy).1,sub_zero,← sq_abs,← rpow_two] at h
  have hb := setIntegral_mono_on (f:=fun _ => |u x| ^ (2:ℝ))
    (integrableOn_const measure_ball_lt_top.ne) (hi.const_mul q).integrableOn
    measurableSet_ball hu
  have hw := hb.trans (setIntegral_le_integral (hi.const_mul q)
    (Eventually.of_forall fun _ => mul_nonneg hq.le (loss_pos ..)))
  rw [setIntegral_const,smul_eq_mul,ball_scale z hr,integral_const_mul] at hw
  apply le_of_mul_le_mul_left _ (mul_pos (rpow_pos_of_pos hr (d:ℝ)) (ball_pos d))
  refine hw.trans_eq ?_
  unfold q outsideFactor row
  rw [mul_rpow hk.le hr.le,rpow_add hr]
  have h := ball_pos d
  field_simp

theorem exterior_mass (ht : 0 < t) (hk : 0 < K) (hr : 0 < R)
    (hm : MeasurableSet S) (hz : ∀ x ∈ S, SeesZero u x R K)
    (hu : Integrable (fun x => |u x| ^ (2:ℝ)) volume)
    (hi : Integrable (loss t u) (volume.prod volume)) :
    (∫ x in S, |u x| ^ (2:ℝ)) ≤ outsideFactor d t K * R^t * ∫ x in S, row t u x := by
  have hj : Integrable (row t u) volume := hi.integral_prod_left
  rw [← integral_const_mul]
  apply integral_mono_ae hu.integrableOn (hj.const_mul _).integrableOn
  filter_upwards [ae_restrict_mem (μ:=volume) hm,ae_restrict_of_ae hi.prod_right_ae] with x hx he
  exact exterior_row ht hk hr (hz x hx) he

theorem exterior_node (ht : 0 < t) (hk : 0 < K) (hr : 0 < R)
    (hv : b*R^d ≤ volume.real S) (hm : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hz : ∀ x ∈ S, SeesZero u x R K)
    (hu : Integrable (fun x => |u x| ^ (2:ℝ)) volume)
    (hi : Integrable (loss t u) (volume.prod volume)) (v : Space d)
    (ha : ∀ x ∈ S, half v x ∈ S ∧ 2*u (half v x) = u x+a) :
    b * (a^2 * R^((d:ℝ)-t)) ≤
      nodalCost d 2 * outsideFactor d t K * ∫ x in S, row t u x := by
  have h := (mul_le_mul_of_nonneg_right hv (rpow_nonneg (abs_nonneg a) (2:ℝ))).trans
    ((one_node (by norm_num : (0:ℝ) < 2) hu v hm hf ha).trans
      (mul_le_mul_of_nonneg_left (exterior_mass ht hk hr hm hz hu hi)
        (by unfold nodalCost; positivity)))
  rw [rpow_two,sq_abs] at h
  rw [rpow_sub hr,rpow_natCast,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ (rpow_pos_of_pos hr _)]
  linarith only [h]

#print axioms exterior_row
#print axioms exterior_node

end NonLocalLib.Application.N11.Critical
