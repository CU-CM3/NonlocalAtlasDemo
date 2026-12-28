module

public import NonLocalLib.Application.I6FifthJoin
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C² test fields and localization of C¹ inputs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
open scoped Convolution ContDiff
open ContinuousLinearMap InnerProductSpace

theorem First.regular (f : First d) : ContDiff ℝ 1 f.u :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_, (innerSL ℝ).continuous.comp f.cgrad,f.derivative⟩

def readGrad (g : Plane d → ℝ) (x : Plane d) :=
  (toDual ℝ (Plane d)).symm (fderiv ℝ g x)

theorem gradient_regular {g : Plane d → ℝ} (hg : ContDiff ℝ (1+1) g) :
    ContDiff ℝ 1 (readGrad g) := by
  have hc := (contDiff_succ_iff_fderiv.mp hg).2.2
  exact ((toDual ℝ (Plane d)).symm.toContinuousLinearEquiv.contDiff).comp hc

def fullField {g : Plane d → ℝ} (hg : ContDiff ℝ (1+1) g) : Field d where
  u := g
  grad := readGrad g
  Hess := fderiv ℝ (readGrad g)
  first x := by
    have he : innerSL ℝ (readGrad g x) = fderiv ℝ g x := by
      exact (toDual ℝ (Plane d)).apply_symm_apply (fderiv ℝ g x)
    rw [he]
    exact (hg.differentiable (by decide) x).hasFDerivAt
  second x := ((gradient_regular hg).differentiable one_ne_zero x).hasFDerivAt
  smooth := (gradient_regular hg).continuous_fderiv one_ne_zero

theorem grad_dist {g : Plane d → ℝ} (hg : ContDiff ℝ (1+1) g) (f : First d) (x : Plane d) :
    dist ((fullField hg).grad x) (f.grad x) = dist (fderiv ℝ g x) (fderiv ℝ f.u x) := by
  rw [← (toDual ℝ (Plane d)).isometry.dist_eq ((fullField hg).grad x) (f.grad x)]
  change dist ((toDual ℝ (Plane d)) ((toDual ℝ (Plane d)).symm (fderiv ℝ g x)))
    (innerSL ℝ (f.grad x)) = _
  rw [LinearIsometryEquiv.apply_symm_apply,(f.derivative x).fderiv]

theorem localize (T : Board d h C N ι σ) (f : First d) :
    ∃ g : Plane d → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      ∀ x ∈ body T, g =ᶠ[𝓝 x] f.u := by
  obtain ⟨r,hb⟩ := (compact_body T).isBounded.subset_ball (0 : Plane d)
  let R := max r 1
  let b : ContDiffBump (0 : Plane d) := ⟨R,R+1,lt_max_of_lt_right zero_lt_one,lt_add_one R⟩
  refine ⟨_,b.contDiff.mul f.regular,b.hasCompactSupport.mul_right,fun x hx => ?_⟩
  filter_upwards [b.eventuallyEq_one_of_mem_ball (ball_subset_ball (le_max_left r 1) (hb hx))] with y hy
  rw [hy,Pi.one_apply,one_mul]

#print axioms fullField
#print axioms localize

end NonLocalLib.Application.I6.Graded.Fifth
