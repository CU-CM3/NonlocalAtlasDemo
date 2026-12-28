module

public import NonLocalLib.Application.H4FifthResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Pointwise generator identities from Laplace transforms of pairs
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
theorem map_good (R : E →L[ℝ] E) (hu : Good u) : Good (fun t => R (u t)) := by
  intro a ha
  refine (R.integrable_comp (hu a ha)).congr (Eventually.of_forall fun t => ?_)
  exact map_smul R _ _

omit [CompleteSpace E] in
theorem scale_good (d : ℝ) (hu : Good u) : Good (fun t => d • u t) := by
  intro a ha
  have h := (hu a ha).smul d
  refine h.congr (Eventually.of_forall fun t => ?_)
  exact smul_comm d _ (u t)

theorem map_lap (R : E →L[ℝ] E) (hu : Good u) (ha : 0 < a) :
    lap a (fun t => R (u t)) = R (lap a u) := by
  rw [lap,lap,← R.integral_comp_comm (hu a ha)]
  simp only [weighted,map_smul]

omit [CompleteSpace E] in
theorem scale_lap (d : ℝ) : lap a (fun t => d • u t) = d • lap a u := by
  rw [lap,lap,← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun t => smul_comm _ d (u t))

theorem lap_graph (hT : Action T) (hu : Good u) (hv : Good v)
    (hc : ContinuousAt u t) (hd : ContinuousAt v t)
    (he : ∀ a > 0, graph T (lap a u) (lap a v)) (ht : 0 < t) :
    graph T (u t) (v t) := by
  rw [hT.identity]
  intro s hs
  obtain ⟨R,hR⟩ := hT.resolvent hs
  rw [← hR,← hR]
  apply local_unique (map_good R hv) ((scale_good s (map_good R hu)).sub hu)
    (R.continuous.continuousAt.comp hd)
    (((R.continuous.continuousAt.comp hc).const_smul _).sub hc) _ ht
  intro a ha
  rw [lap_sub ha (scale_good s (map_good R hu)) hu,scale_lap,map_lap R hu ha,
    map_lap R hv ha,hR,hR]
  exact hT.identity.mp (he _ ha) s hs

#print axioms lap_graph

end NonLocalLib.Application.H4.Fifth
