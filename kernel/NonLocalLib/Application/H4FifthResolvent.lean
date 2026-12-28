module

public import NonLocalLib.Application.H4FifthLaplaceLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Resolvent vectors in the domain of a semigroup generator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}
variable {β t a : ℝ}

omit [CompleteSpace E] in
theorem scale_graph (hg : graph T x y) (a : ℝ) : graph T (a • x) (a • y) := by
  have he : orbit T (a • x) = a • orbit T x := by
    ext r
    exact map_smul _ _ _
  rw [graph,he]
  exact HasDerivWithinAt.const_smul a hg

theorem primitive_graph (hT : Action T) (x : E) (ht : 0 ≤ t) :
    graph T (prim (orbit T x) t) (orbit T x t - x) := by
  have hs : HasDerivAt (fun r => prim (orbit T x) (r+t)) (orbit T x t) 0 := by
    have h := (prim_deriv (hT.strong x) (0+t)).scomp 0 ((hasDerivAt_id' (0:ℝ)).add_const t)
    simpa only [zero_add,one_smul,Function.comp_def] using h
  have hh := hs.sub (prim_deriv (hT.strong x) 0)
  rw [show orbit T x 0 = x from hT.start _] at hh
  refine hh.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (show (0:ℝ) ∈ Ici 0 from le_rfl)
  filter_upwards [self_mem_nhdsWithin] with r hr
  change T r (prim (orbit T x) t) = prim (orbit T x) (r+t) - prim (orbit T x) r
  have hi : IntervalIntegrable (orbit T x) volume 0 t := (hT.strong x).intervalIntegrable 0 t
  rw [prim,← (T r).intervalIntegral_comp_comm hi]
  have he : (∫ s in (0:ℝ)..t, T r (orbit T x s)) = ∫ s in (0:ℝ)..t, orbit T x (r+s) := by
    rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs => (hT.add r hr _ hs.1.le x).symm
  rw [he,intervalIntegral.integral_comp_add_left,add_zero,eq_sub_iff_add_eq,add_comm,
    prim,prim,intervalIntegral.integral_add_adjacent_intervals
      ((hT.strong x).intervalIntegrable _ _) ((hT.strong x).intervalIntegrable _ _)]

theorem resolvent_graph (hT : Action T) (x : E) (ha : 0 < a) :
    graph T (lap a (orbit T x)) (a • lap a (orbit T x) - x) := by
  have hv := (hT.curve x).good
  have hc := (curve_const x).good
  have hg := hT.weighted_graph (good_prim hv) (hv.sub hc) (fun _ => primitive_graph hT x) ha
  have h := scale_graph hg a
  rwa [lap_prim hv ha,lap_sub ha hv hc,lap_const ha,smul_sub,smul_smul,smul_smul,
    mul_one_div,div_self ha.ne',one_smul,one_smul] at h

#print axioms resolvent_graph

end NonLocalLib.Application.H4.Fifth
