module

public import NonLocalLib.Application.B7FlowConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · The time derivative has nonnegative work at zero initial data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}

variable {u d : Paths T V} {x : H}


theorem lift_left (B : V →L[ℝ] H) (u : Paths T V) :
    lift T B (left u) = left (lift T B u) := by
  apply Lp.ext
  filter_upwards [left_ae u,lift_ae B (left u),left_ae (lift T B u)] with t ha hb hc
  rw [hb,ha,hc,lift_past]

omit [CompleteSpace V] in
theorem lift_sym (B : V →L[ℝ] V) (hB : ∀ a b, ⟪B a,b⟫ = ⟪a,B b⟫)
    (u v : Paths T V) : ⟪lift T B u,v⟫ = ⟪u,lift T B v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae B u,lift_ae B v] with t ht hu
  rw [ht,hu,hB]

theorem time_pos (J : V →L[ℝ] H) (n : ℕ) (d : Paths T V) :
    0 ≤ ⟪lift T (resolvent J n) (left d),d⟫ := by
  have h := by_parts d (lift T (resolvent J n) d)
  rw [lift_total,← lift_left,← lift_sym _ (resolve_sym J n),
    real_inner_comm (lift T (resolvent J n) (left d)),← two_mul] at h
  linarith only [h,positive J n (total d)]

theorem Primitive.positive_work (hu : Primitive J 0 u d) (hj : Function.Injective J) :
    0 ≤ ⟪u,d⟫ := by
  have ht := (smooth_paths hj u).inner (𝕜 := ℝ) (tendsto_const_nhds (x := d))
  apply ge_of_tendsto ht
  filter_upwards with n
  have he : lift T (smooth J n) u = lift T (resolvent J n) (left d) := by
    apply Lp.ext
    filter_upwards [hu,left_ae d,lift_ae (smooth J n) u,lift_ae (resolvent J n) (left d)]
      with t hm hl ha hb
    rw [ha,hb,hl,smooth,comp_apply,hm,map_zero,zero_add]
  rw [he]
  exact time_pos J n d

theorem Primitive.sub (hu : Primitive J x u d)
    {v e : Paths T V} (hv : Primitive J x v e) : Primitive J 0 (u-v) (d-e) := by
  filter_upwards [hu,hv,Lp.coeFn_sub u v] with t ha hb hc
  have he : past (d-e) t = past d t - past e t := by
    rw [past,past,past,← integral_sub (path_int d).integrableOn (path_int e).integrableOn]
    exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub d e))
  rw [hc,Pi.sub_apply,map_sub,ha,hb,he,map_zero]
  abel

theorem coercive_unique (hj : Function.Injective J) (hm : 0 < m)
    (hc : ∀ z, m * ‖z‖^2 ≤ ⟪A z,z⟫) {f v : Paths T V}
    (hu : Primitive J x u (f-A u)) (hv : Primitive J x v (f-A v)) : u = v := by
  have h := (hu.sub hv).positive_work hj
  rw [sub_sub_sub_cancel_left,← map_sub,show v-u = -(u-v) by abel, map_neg,inner_neg_right,real_inner_comm] at h
  have hl := hc (u-v)
  by_contra hne
  have hp : 0 < m * ‖u-v‖^2 := mul_pos hm (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  linarith only [h,hl,hp]

#print axioms coercive_unique

end NonLocalLib.Application.B7.Flow
