module

public import NonLocalLib.Kernel.BoxFlux
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# Coordinate calculus for Dirichlet polynomials

Differentiate in one coordinate and commute two coordinate derivatives. A minor is expressed as the difference of two divergence terms.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BoxFlux

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open scoped ContDiff


variable {d : ℕ} {f g : R d → ℝ} {x : R d} {i j k : Fin d}

theorem continuous_deriv (hf : ContDiff ℝ 1 f) (i : Fin d) :
    Continuous (deriv i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem smooth (hf : ContDiff ℝ ∞ f) (i : Fin d) : ContDiff ℝ ∞ (deriv i f) :=
  (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).clm_apply contDiff_const

theorem mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d) (x : R d) :
    deriv i (fun z => f z * g z) x = deriv i f x * g x + f x * deriv i g x := by
  change fderiv ℝ (f*g) x _ = _
  rw [(((hf.differentiable one_ne_zero) x).hasFDerivAt.mul
    ((hg.differentiable one_ne_zero) x).hasFDerivAt).fderiv]
  change f x * deriv i g x + g x * deriv i f x = _
  ring

theorem commute (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : R d) :
    deriv i (deriv j f) x = deriv j (deriv i f) x := by
  have h := (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).differentiable (by simp) x
  have hg (k : Fin d) : HasFDerivAt (deriv k f)
      ((ContinuousLinearMap.apply ℝ ℝ (e d k)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (e d k)).hasFDerivAt.comp x h.hasFDerivAt
  change fderiv ℝ (deriv j f) x _ = fderiv ℝ (deriv i f) x _
  rw [(hg _).fderiv,(hg _).fderiv]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (e d i) (e d j)

theorem minor (hf : ContDiff ℝ ∞ f) (i j k : Fin d) (x : R d) :
    deriv i (deriv i f) x * deriv j (deriv k f) x -
        deriv j (deriv i f) x * deriv i (deriv k f) x =
      deriv j (fun z => deriv i (deriv i f) z * deriv k f z) x -
        deriv i (fun z => deriv j (deriv i f) z * deriv k f z) x := by
  rw [mul ((smooth (smooth hf i) i).of_le (by simp)) ((smooth hf k).of_le (by simp)),
    mul ((smooth (smooth hf i) j).of_le (by simp)) ((smooth hf k).of_le (by simp)),
    commute (smooth hf i) j i x]
  ring

#print axioms minor


end NonLocalLib.Kernel.BoxFlux
