module

public import NonLocalLib.Application.C9RoundTwo
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal Convolution

namespace NonLocalLib.Application.C9

variable {n : ℕ} {s : ℝ} {u : Space n → ℝ}

local notation "R" => Space n

/-- Constant γ(N,α) for the Riesz potential in the 2016 version. -/
def gammaRiesz (n : ℕ) (α : ℝ) :=
  Real.Gamma (((n:ℝ) - α) / 2) /
    (Real.pi ^ ((n:ℝ)/2) * 2 ^ α * Real.Gamma (α/2))

def potential (s : ℝ) (u : R → ℝ) :=
  riesz n s (gammaRiesz n (1-s)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u

/-- The weak action in (6) along an arbitrary direction e. -/
def fractionalAction (s : ℝ) (u : R → ℝ) (e : R) (v : R → ℝ) :=
  -(∫ x, potential s u x * fderiv ℝ v x e)

theorem kernel_local [NeZero n] (lt : s < 1) :
    LocallyIntegrable (riesz n s (gammaRiesz n (1-s))) volume := by
  apply locallyIntegrable_of_norm_le_rpow Module.finrank_pos
    (C := ‖gammaRiesz n (1-s)‖) (α := (n : ℝ) - 1 + s)
  · simp only [finrank_euclideanSpace_fin]
    linarith
  · filter_upwards with z
    rw [riesz,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  · exact (measurable_const.mul (measurable_norm.pow measurable_const)).aestronglyMeasurable

theorem derivative_support (hc : HasCompactSupport u) (v : R) :
    HasCompactSupport (fun y => fderiv ℝ u y v) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ)
  intro y hy
  apply subset_tsupport
  intro h
  change fderiv ℝ u y = 0 at h
  exact hy (by simp [h])

-- claim: C9-t1-2@1
/-- Shieh and Spector, Theorem 1.2, p. 5. The potential and the
potential of each directional derivative exist as ordinary integrals.
Identify the continuous representative with the derivative in (6)
by testing against every smooth compactly supported function. -/
theorem distributionalGradient [NeZero n] (_hs : 0 < s) (lt : s < 1)
    (hd : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (e : R) :
    let D := potential s (fun y => fderiv ℝ u y e)
    let I := riesz n s (gammaRiesz n (1-s))
    ConvolutionExists I u (ContinuousLinearMap.mul ℝ ℝ) volume ∧
    ConvolutionExists I (fun y => fderiv ℝ u y e) (ContinuousLinearMap.mul ℝ ℝ) volume ∧
    Continuous D ∧ (∀ x, fderiv ℝ (potential s u) x e = D x) ∧
    ∀ v : R → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      Integrable (fun x => potential s u x * fderiv ℝ v x e) ∧
      Integrable (fun x => D x * v x) ∧
      fractionalAction s u e v = ∫ x, D x * v x := by
  intro D I
  have i := kernel_local (n:=n) lt
  have a : ContDiff ℝ ∞ (potential s u) := hc.contDiff_convolution_right _ i hd
  have du : Continuous (fun y => fderiv ℝ u y e) :=
    (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have eq (x) : fderiv ℝ (potential s u) x e = D x :=
    derivativeRiesz lt _ hc (hd.of_le (by simp)) x e
  have d : Continuous D := by
    simp_rw [show D = fun x => fderiv ℝ (potential s u) x e from (funext eq).symm]
    exact (a.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨hc.convolutionExists_right _ i hd.continuous,
    (derivative_support hc e).convolutionExists_right _ i du,d,eq,?_⟩
  intro v hv sv
  have dv : Continuous (fun y => fderiv ℝ v y e) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have k : Integrable (fun x => potential s u x * fderiv ℝ v x e) := (a.continuous.mul dv).integrable_of_hasCompactSupport
    ((derivative_support sv e).mul_left)
  have j : Integrable (fun x => D x * v x) := (d.mul hv.continuous).integrable_of_hasCompactSupport sv.mul_left
  have w : Integrable (fun x => potential s u x * v x) := (a.continuous.mul hv.continuous).integrable_of_hasCompactSupport sv.mul_left
  have l : Integrable (fun x => fderiv ℝ (potential s u) x e * v x) := by
    simp_rw [eq]
    exact j
  refine ⟨k,j,?_⟩
  have id := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable l k w
    (fun x _ => a.differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)
  simp_rw [eq] at id
  rw [fractionalAction,id,neg_neg]

#print axioms distributionalGradient

end NonLocalLib.Application.C9
