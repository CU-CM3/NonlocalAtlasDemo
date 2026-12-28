module

public import NonLocalLib.Application.H4FifthStable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Uniqueness in the full generator domain via a resolvent identity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E}

namespace Evolution
variable (q : Evolution T β x u v)
include q

theorem transform (hT : Action T) (ha : 0 < a) :
    lap a u = (a^(β-1)) • lap (a^β) (orbit T x) := by
  have hp := Real.rpow_pos_of_pos ha β
  have hg : graph T (lap a u) (lap a v) := by
    refine hT.average (q.state.good a ha) (q.field a ha) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hi : HasDerivWithinAt (orbit T (u t)) (v t) (Ici 0) 0 := q.generator t ht
    have he : orbit T (Real.exp (-a*t) • u t) = Real.exp (-a*t) • orbit T (u t) := by
      ext r
      exact map_smul _ _ _
    rw [weighted,weighted,graph,he]
    exact hi.const_smul _
  have eq := hT.identity.mp hg (a^β) hp
  obtain ⟨R,hR⟩ := hT.resolvent hp
  rw [← hR,← hR,q.equation _ ha,map_sub,map_smul,map_smul] at eq
  rw [← hR]
  exact (sub_right_inj.mp eq).symm

theorem unique (H : Stable P U β) (hT : Action T) :
    u = mix P U (orbit T x) := by
  have hi := curve H.clock (hT.curve x)
  ext t
  rcases le_or_gt t 0 with ht|ht
  · rw [q.initial _ ht,start H.clock _ ht,orbit,hT.start]
  exact H6Laplace.unique q.state.good hi.good q.state.cont hi.cont
    (fun a ha => (q.transform hT ha).trans (H.transform (hT.curve x) ha).symm) ht

#print axioms unique

end Evolution

-- claim: H4-t3-1@1
/-- The generator-domain existence and uniqueness step for (3.1),
including the full Banach-valued initial condition and Caputo symbol.
The spatial identification with the classical Dirichlet Laplacian
is separate. -/
theorem stable_evolution (H : Stable P U β) (hT : Action T) (hf : graph T x y) :
    Evolution T β x (mix P U (orbit T x)) (mix P U (orbit T y)) ∧
    ∀ u v, Evolution T β x u v → u = mix P U (orbit T x) :=
  ⟨H.solves hT hf,fun _ _ q => q.unique H hT⟩

#print axioms stable_evolution

end NonLocalLib.Application.H4.Fifth
