module

public import NonLocalLib.Application.C9FourierDerivative
public import NonLocalLib.Application.C10PotentialDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal Convolution

namespace NonLocalLib.Application.C9

variable {n : ℕ} {s : ℝ} {u : Space n → ℝ}

local notation "R" => Space n

open NonLocalLib.Kernel
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Increment
open scoped FourierTransform Real SchwartzMap

variable {v : Space n → ℝ}

/-- A representative of (6) along a unit coordinate. -/
def partialRiesz (s : ℝ) (u : R → ℝ) (j : Fin n) (x : R) :=
  ⟪axis j,C10.grad s u x⟫

theorem partial_integrable [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (j : Fin n) :
    Integrable (partialRiesz s u j) ∧ MemLp (partialRiesz s u j) 2 volume := by
  obtain ⟨_,_,_,hi,B,b⟩ := smoothGradient hs lt d c
  have i : Integrable (partialRiesz s u j) := hi.const_inner (𝕜:=ℝ) (axis j)
  refine ⟨i,(memLp_two_iff_integrable_sq_norm i.1).mpr ?_⟩
  apply (i.norm.const_mul (‖axis j‖ * B)).mono' (i.1.norm.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (b x) (norm_nonneg _))) (norm_nonneg _)

theorem partial_test [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (j : Fin n)
    (h : ContDiff ℝ ∞ v) (k : HasCompactSupport v) :
    Integrable (fun x => potential s u x * fderiv ℝ v x (axis j)) ∧
    Integrable (fun x => partialRiesz s u j x * v x) ∧
    fractionalAction s u (axis j) v = ∫ x, partialRiesz s u j x * v x :=
  action_gradient hs lt (c.toSchwartzMap d) _ h k

/-- Duality of the Riesz potential against the derivative of a
test. Only L¹ is needed here. The argument uses no semigroup
identity that would require 2−2s to be below the dimension. -/
theorem outer_pair [NeZero n] (hs : 0 < s) (lt : s < 1) (i : Integrable u) (j : Fin n)
    (h : ContDiff ℝ ∞ v) (k : HasCompactSupport v) :
    Integrable (fun x => potential s u x * fderiv ℝ v x (axis j)) ∧
    fractionalAction s u (axis j) v =
      -(∫ x, u x * partialRiesz s v j x) := by
  obtain ⟨dv,cs⟩ := ordinarySmooth h k (axis j)
  obtain ⟨B,b⟩ := cs.exists_bound_of_continuous dv.continuous
  have hdv := dv.continuous.integrable_of_hasCompactSupport (μ:=volume) cs
  obtain ⟨a,q⟩ := potentialTests hs lt i dv.continuous.measurable hdv b
  have eq (x : R) : potential s u x * fderiv ℝ v x (axis j) =
      factor n s * (ordinary v (axis j) x • measurePotential s volume u x) := by
    rw [potential_eq hs,smul_eq_mul,ordinary]
    ring
  refine ⟨(a.const_mul _).congr (Eventually.of_forall fun x => (eq x).symm),?_⟩
  unfold fractionalAction
  simp_rw [eq]
  rw [integral_const_mul,q,← integral_integral_swap
    (mixedInt hs lt i dv.continuous.measurable hdv b),← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [partialRiesz,potentialSmooth hs lt h k]
  simp only [mixed,smul_eq_mul,integral_mul_const]
  ring

theorem partial_transform [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (j : Fin n) (ξ : R) :
    𝓕 (toC (partialRiesz s u j)) ξ = positiveSymbol s ξ j * 𝓕 (toC u) ξ := by
  change 𝓕 (component (C10.grad s (⇑(c.toSchwartzMap d))) (axis j)) ξ = _
  rw [real_symbol hs lt,real_inner_comm,axis,EuclideanSpace.basisFun_inner]
  change _ * 𝓕 (toC u) ξ = _
  simp only [positiveSymbol,dual,Complex.ofReal_mul]
  ring

theorem opposite (s : ℝ) (ξ : R) (j : Fin n) :
    positiveSymbol s (-ξ) j = -positiveSymbol s ξ j := by
  simp [positiveSymbol]

end NonLocalLib.Application.C9
