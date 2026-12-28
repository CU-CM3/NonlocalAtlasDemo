module

public import NonLocalLib.Kernel.SobolevCut
public import NonLocalLib.Kernel.FractionalRestriction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Interior operator and exterior pairing

Here Q acts on physical L² data, for instance multiplication by a
bounded potential. Neither the potential nor its adjoint contributes
when the datum is supported on the exterior patch.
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

theorem laplace_pair (hs : 0 ≤ s) (x y : Data E) :
    inner ℂ (laplace s x) y = inner ℂ x (laplace s y) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [laplace_ae hs x,laplace_ae hs y] with ξ hx hy
  rw [hx,hy,RCLike.inner_apply,RCLike.inner_apply,map_mul]
  have hr : conj (symbol s ξ) = symbol s ξ := Complex.conj_ofReal _
  rw [hr]
  ring

def equation (s : ℝ) (U : Set E) (Q : Data E →L[ℂ] Data E) :
    Data E →L[ℂ] Data E :=
  laplace s + (ContinuousLinearMap.adjoint (restrictField s U)).comp
    (Q.comp (restrictField s U))

def interior (s : ℝ) (U : Set E) (Q : Data E →L[ℂ] Data E) :
    Data E →L[ℂ] space s U :=
  (space s U).orthogonalProjectionOnto.comp (equation s U Q)

def dirichlet (s : ℝ) (U : Set E) (Q : Data E →L[ℂ] Data E) :
    space s U →L[ℂ] space s U :=
  (interior s U Q).comp (space s U).subtypeL

theorem weak_equation (s : ℝ) (U : Set E) (Q : Data E →L[ℂ] Data E)
    (x : Data E) (w : space s U) :
    inner ℂ w (interior s U Q x) = inner ℂ (w : Data E) (laplace s x) +
      inner ℂ (restrictField s U w) (Q (restrictField s U x)) := by
  rw [interior,ContinuousLinearMap.comp_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change inner ℂ (w : Data E) (laplace s x + ContinuousLinearMap.adjoint
    (restrictField s U) (Q (restrictField s U x))) = _
  rw [inner_add_right,ContinuousLinearMap.adjoint_inner_right]

theorem exterior_pair (hs : 0 ≤ s) (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hd : Disjoint U W) (Q : Data E →L[ℂ] Data E) (f : space s W) (w : space s U) :
    inner ℂ (interior s U Q f) w = inner ℂ f (fromTrial s U W w) := by
  rw [← inner_conj_symm,weak_equation,outside hs hU hW hd,map_zero,
    inner_zero_right,add_zero,inner_conj_symm,laplace_pair hs]
  exact (trial_inner s w f).symm

#print axioms weak_equation
#print axioms exterior_pair

end NonLocalLib.Kernel.FractionalObservation
