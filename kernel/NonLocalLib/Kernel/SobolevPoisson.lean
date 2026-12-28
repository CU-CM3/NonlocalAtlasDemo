module

public import NonLocalLib.Kernel.SobolevBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Solving for a prescribed exterior trace

For a bijective restricted equation, use its bounded inverse to correct
exterior data. The interior restriction is the negative of the physical
field induced by that correction.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Kernel.FractionalObservation
open RadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {U W : Set E}

open scoped Classical

variable {Q : Data E →L[ℂ] Data E}
variable (b : Function.Bijective (dirichlet s U Q))

def solver (b : Function.Bijective (dirichlet s U Q)) : space s U ≃L[ℂ] space s U :=
  (ContinuousLinearEquiv.ofBijective (dirichlet s U Q)
    (LinearMap.ker_eq_bot.mpr b.1) (LinearMap.range_eq_top.mpr b.2)).symm

theorem solver_left (w : space s U) :
    solver b (interior s U Q w) = w :=
  (solver b).apply_symm_apply w

theorem solver_right (w : space s U) :
    interior s U Q (solver b w) = w :=
  (solver b).symm_apply_apply w

def response (b : Function.Bijective (dirichlet s U Q)) : space s U →L[ℂ] Data E :=
  (restrictField s U).comp ((space s U).subtypeL.comp (solver b).toContinuousLinearMap)

def extension (W : Set E) (b : Function.Bijective (dirichlet s U Q)) :
    space s W →L[ℂ] Data E :=
  (space s W).subtypeL - (space s U).subtypeL.comp
    ((solver b).toContinuousLinearMap.comp ((interior s U Q).comp (space s W).subtypeL))

theorem extension_eq (f : space s W) :
    extension W b f = (f : Data E) - solver b (interior s U Q f) := rfl

theorem solves (f : space s W) : interior s U Q (extension W b f) = 0 := by
  rw [extension_eq,map_sub,solver_right,sub_self]

theorem trace (f : space s W) : extension W b f - (f : Data E) ∈ space s U := by
  rw [extension_eq,sub_right_comm,sub_self,zero_sub]
  exact Submodule.neg_mem _ (Subtype.property _)

theorem restrict_extension (hs : 0 ≤ s) (hU : MeasurableSet U)
    (hW : MeasurableSet W) (hd : Disjoint U W) (f : space s W) :
    restrictField s U (extension W b f) = -response b (interior s U Q f) := by
  rw [extension_eq,map_sub,outside hs hU hW hd,zero_sub]
  rfl

theorem response_of_trial (w : space s U) :
    response b (interior s U Q w) = restrictField s U w := by
  change restrictField s U (solver b (interior s U Q w)) = _
  rw [solver_left]

#print axioms solves
#print axioms restrict_extension

end NonLocalLib.Kernel.FractionalObservation
