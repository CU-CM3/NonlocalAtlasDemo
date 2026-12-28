module

public import NonLocalLib.Kernel.SobolevDefect
public import NonLocalLib.Kernel.SobolevPoisson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# From the absence of a zero mode to solvability

On the trial space, the Dirichlet operator is a nonzero scalar times
the identity plus a compact perturbation. The inhomogeneous solver follows
from the Fredholm alternative even for non-self-adjoint potentials.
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

theorem equation_apply (s : ℝ) (U : Set E) (Q : Data E →L[ℂ] Data E) (x : Data E) :
    equation s U Q x = laplace s x +
    (ContinuousLinearMap.adjoint (restrictField s U)) (Q (restrictField s U x)) := rfl

theorem compact_residual (hs : 0 < s) (hl : s < 1)
    (ho : MeasurableSet U) (hu : volume U ≠ ∞) (Q : Data E →L[ℂ] Data E) :
    IsCompactOperator ((principal s : ℂ) • (1 : space s U →L[ℂ] space s U) -
      dirichlet s U Q) := by
  let P := (space s U).orthogonalProjectionOnto
  let R := restrictField s U
  let D := defectOp (E:=E) s - (ContinuousLinearMap.adjoint R).comp Q
  have h : (principal s : ℂ) • (1 : space s U →L[ℂ] space s U) - dirichlet s U Q =
      (P.comp D).comp (R.comp (space s U).subtypeL) := by
    apply ContinuousLinearMap.ext
    intro w
    change (principal s : ℂ) • w - P (equation s U Q w) =
      P (defectOp s (restrictField s U w) - (ContinuousLinearMap.adjoint R)
        (Q (restrictField s U w)))
    rw [equation_apply,inside hs.le ho,principal_split hs hl,map_sub,map_sub,map_smul,map_add]
    have hp : P (w : Data E) = w :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
    rw [hp,sub_add_eq_sub_sub]
  rw [h]
  exact ((rellich hs ho hu).comp_clm (space s U).subtypeL).clm_comp (P.comp D)

theorem solvable (hs : 0 < s) (hl : s < 1)
    (ho : MeasurableSet U) (hu : volume U ≠ ∞) {Q : Data E →L[ℂ] Data E}
    (unique : ∀ w, dirichlet s U Q w = 0 → w = 0) :
    Function.Bijective (dirichlet s U Q) := by
  let c := (principal s : ℂ)
  let T := c • (1 : space s U →L[ℂ] space s U) - dirichlet s U Q
  have hc : c ≠ 0 := by
    unfold c principal
    exact_mod_cast (ne_of_gt (by positivity : 0 < (2*π)^(2*s)))
  have hk : IsCompactOperator T := compact_residual hs hl ho hu Q
  rcases hk.hasEigenvalue_or_mem_resolventSet hc with he | hr
  · obtain ⟨w,hw,hn⟩ := he.exists_hasEigenvector
    have heq := Module.End.mem_eigenspace_iff.mp hw
    change c • w - dirichlet s U Q w = c • w at heq
    exact False.elim (hn (unique w (sub_eq_self.mp heq)))
  rw [spectrum.mem_resolventSet_iff,ContinuousLinearMap.isUnit_iff_bijective] at hr
  change Function.Bijective (c • (1 : space s U →L[ℂ] space s U) - T) at hr
  have hr' : c • (1 : space s U →L[ℂ] space s U) - T = dirichlet s U Q :=
    sub_sub_cancel (c • (1 : space s U →L[ℂ] space s U)) (dirichlet s U Q)
  rw [hr'] at hr
  exact hr

#print axioms compact_residual
#print axioms solvable

end NonLocalLib.Kernel.FractionalObservation
