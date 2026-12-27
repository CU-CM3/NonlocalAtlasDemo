module

public import NonLocalLib.Application.B7FlowDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Backward test paths and time-independent maps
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


def test (T : ℝ) : Paths T V →ₗ[ℝ] Paths T V where
  toFun := right
  map_add' u v := by
    apply Lp.ext
    filter_upwards [right_ae (u+v),right_ae u,right_ae v,Lp.coeFn_add (right u) (right v)]
      with t ht hu hv he
    rw [ht,he,Pi.add_apply,hu,hv,future,future,future,
      ← integral_add (path_int u).integrableOn (path_int v).integrableOn]
    exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add u v))
  map_smul' c u := by
    change right (c • u) = c • right u
    apply Lp.ext
    filter_upwards [right_ae (c • u),right_ae u,Lp.coeFn_smul c (right u)] with t ht hu he
    rw [ht,he,Pi.smul_apply,hu,future,future,← integral_smul]
    exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c u))

def accum (T : ℝ) : Paths T V →ₗ[ℝ] V where
  toFun := total
  map_add' u v := by
    unfold total
    rw [← integral_add (path_int u) (path_int v)]
    exact integral_congr_ae (Lp.coeFn_add u v)
  map_smul' c u := by
    change total (c • u) = c • total u
    unfold total
    rw [← integral_smul]
    exact integral_congr_ae (Lp.coeFn_smul c u)

abbrev lift (T : ℝ) (J : V →L[ℝ] H) : Paths T V →L[ℝ] Paths T H :=
  J.compLpL 2 (clock T)

omit [CompleteSpace V] [CompleteSpace H] in
theorem lift_ae (J : V →L[ℝ] H) (u : Paths T V) :
    ∀ᵐ t ∂clock T, lift T J u t = J (u t) := J.coeFn_compLpL u

theorem lift_future (J : V →L[ℝ] H) (u : Paths T V) :
    lift T J (right u) = right (lift T J u) := by
  apply Lp.ext
  filter_upwards [lift_ae J (right u),right_ae u,right_ae (lift T J u)] with t ha hb hc
  rw [ha,hb,hc,future,future,← J.integral_comp_comm (path_int u).integrableOn]
  exact integral_congr_ae (ae_restrict_of_ae (EventuallyEq.symm (lift_ae J u)))

theorem lift_past (J : V →L[ℝ] H) (u : Paths T V) (t : ℝ) :
    past (lift T J u) t = J (past u t) := by
  rw [past,past,← J.integral_comp_comm (path_int u).integrableOn]
  exact integral_congr_ae (ae_restrict_of_ae (lift_ae J u))

theorem lift_total (J : V →L[ℝ] H) (u : Paths T V) :
    total (lift T J u) = J (total u) := by
  rw [total,total,← J.integral_comp_comm (path_int u)]
  exact integral_congr_ae (lift_ae J u)

theorem lift_pair (J : V →L[ℝ] H) (u : Paths T V) :
    2 * ⟪lift T J u,lift T J (right u)⟫ = ‖J (total u)‖^2 := by
  rw [lift_future,future_pair,lift_total]

end NonLocalLib.Application.B7.Flow
