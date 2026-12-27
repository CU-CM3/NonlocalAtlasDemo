module

public import NonLocalLib.Application.B7FlowTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Time integration on complementary triangles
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


theorem const_pair (u : Paths T V) (x : V) :
    (∫ t, ⟪u t,x⟫ ∂clock T) = ⟪total u,x⟫ := by
  simp_rw [real_inner_comm x]
  exact integral_inner (path_int u) _

omit [CompleteSpace V] in
theorem product_int (u v : Paths T V) : Integrable (fun p : ℝ × ℝ => ⟪u p.1,v p.2⟫)
    ((clock T).prod (clock T)) := by
  have hm := ((Lp.stronglyMeasurable u).comp_measurable
    (measurable_fst (β := ℝ))).inner (𝕜 := ℝ) ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
  refine ((path_int u).norm.mul_prod (path_int v).norm).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => norm_inner_le_norm _ _

theorem triangle (u v : Paths T V) : ⟪left u,v⟫ = ⟪u,right v⟫ := by
  let F (t r : ℝ) := if t ≤ r then ⟪u t,v r⟫ else 0
  have hi : Integrable (Function.uncurry F) ((clock T).prod (clock T)) :=
    (product_int u v).indicator (measurableSet_le measurable_fst measurable_snd)
  have h₁ : ⟪u,right v⟫ = ∫ t, ∫ r, F t r ∂clock T ∂clock T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [right_ae v] with t ht
    rw [ht,future,← integral_Ici_eq_integral_Ioi,← integral_inner
      (Integrable.integrableOn (path_int v))]
    exact (integral_indicator (f := fun r => ⟪u t,v r⟫) measurableSet_Ici).symm
  rw [h₁,integral_integral_swap hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [left_ae u] with r hr
  rw [hr,past,real_inner_comm,← integral_inner (Integrable.integrableOn (path_int u))]
  simp_rw [real_inner_comm _ (v r)]
  exact (integral_indicator (f := fun t => ⟪u t,v r⟫) measurableSet_Iic).symm

theorem by_parts (u v : Paths T V) :
    ⟪left u,v⟫ + ⟪u,left v⟫ = ⟪total u,total v⟫ := by
  rw [triangle,← inner_add_right,L2.inner_def,← const_pair]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (right v) (left v),right_ae v,left_ae v] with t ha hr hl
  rw [ha,Pi.add_apply,hr,hl,add_comm,split_time]

theorem past_pair (u : Paths T V) : 2*⟪u,left u⟫ = ‖total u‖^2 := by
  have h := by_parts u u
  rw [real_inner_self_eq_norm_sq,real_inner_comm u,← two_mul] at h
  exact h

theorem future_pair (u : Paths T V) : 2*⟪u,right u⟫ = ‖total u‖^2 := by
  rw [← triangle,real_inner_comm,past_pair]

end NonLocalLib.Application.B7.Flow
