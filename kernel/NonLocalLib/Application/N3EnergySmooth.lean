module

public import NonLocalLib.Application.N3EnergyExistence
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · From the smooth local solution to quantitative data

On p. 289 the local solution is extended by zero through the
right collar. A C⁴ extension on a neighborhood of [0,2]
suffices. Continuity of the fourth derivative on that compact
interval supplies a modulus for the third derivative. The
local equation itself will be used only on (0,1).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {a : ℝ} {u : ℝ → ℝ}

def sourceOf (u : ℝ → ℝ) (x : ℝ) := -deriv (deriv u) x

theorem smooth_data (smooth : ∀ x ∈ Icc (0:ℝ) 2, ContDiffAt ℝ 4 u x)
    (slope : deriv u 0 = a) :
    ∃ A : ℝ, 0 ≤ A ∧ FluxData A a u (deriv u) (sourceOf u) (deriv (sourceOf u)) := by
  let f := sourceOf u
  have du (x : ℝ) (hx : x ∈ Icc 0 2) : ContDiffAt ℝ 3 (deriv u) x :=
    (smooth x hx).derivWithin (by norm_num)
  have df (x : ℝ) (hx : x ∈ Icc 0 2) : ContDiffAt ℝ 2 f x := by
    have h : ContDiffAt ℝ 2 (deriv (deriv u)) x := (du x hx).derivWithin (by norm_num)
    exact h.neg
  have dg (x : ℝ) (hx : x ∈ Icc 0 2) : ContDiffAt ℝ 1 (deriv f) x :=
    (df x hx).derivWithin (by norm_num)
  have cg : ContinuousOn (deriv f) (Icc 0 2) :=
    fun x hx => (dg x hx).continuousAt.continuousWithinAt
  have cdg : ContinuousOn (deriv (deriv f)) (Icc 0 2) := by
    intro x hx
    have h : ContDiffAt ℝ 0 (deriv (deriv f)) x := (dg x hx).derivWithin (by simp)
    exact h.continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cdg
  have pos : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
  refine ⟨max A B,pos.trans (le_max_left _ _),?_,?_,?_,slope,?_,?_⟩
  · exact fun x hx => ((smooth x hx).differentiableAt (by norm_num)).hasDerivAt
  · intro x hx
    simp only [sourceOf,neg_neg]
    exact ((du x hx).differentiableAt (by norm_num)).hasDerivAt
  · exact fun x hx => ((df x hx).differentiableAt (by norm_num)).hasDerivAt
  · intro x hx
    exact (Real.norm_eq_abs _).ge.trans ((hA x hx).trans (le_max_left _ _))
  · intro x hx y hy
    have h := (convex_Icc (0:ℝ) 2).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (dg t ht).differentiableAt_one) hB hy hx
    simp only [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

#print axioms smooth_data

end NonLocalLib.Application.N3.Mixed
