module

public import NonLocalLib.Application.H7FifthApproximation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Dominated convergence for the integrated evolution law
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}
namespace Interval
namespace Physical
variable (hs : s ∈ Ioo (0:ℝ) 1) (hr : 3/4 < s)



include hs hr
theorem fractional_limit (ha : 0 < α) (ha' : α < 1)
    {u : ℕ → Pivot} {v : Pivot} {y : ℕ → ℝ → Pivot} {x : ℝ → Pivot}
    (h : Tendsto u atTop (𝓝 v)) (hy : ∀ n, Continuous (y n))
    (he : ∀ n t, Solution (2*s) α t (u n) (y n))
    (hx : ∀ r, 0 ≤ r → Tendsto (fun n => y n r) atTop (𝓝 (x r))) (ht : 0 < t) :
    Tendsto (fun n => realFractional α (y n) t) atTop (𝓝 (realFractional α x t)) := by
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u h)
  let w (r : ℝ) := r^(α-1) / Real.Gamma α
  have hw : Integrable w (volume.restrict (Ioo 0 t)) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := α-1) ht).mpr (by linarith) :
      Integrable _ _).div_const _
  unfold realFractional
  apply tendsto_integral_of_dominated_convergence (fun r => ‖w r‖ * M)
  · intro n
    exact hw.aestronglyMeasurable.smul
      ((hy n).comp (continuous_const.sub continuous_id')).aestronglyMeasurable
  · exact hw.norm.mul_const M
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr'
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((contractive hs hr ha ha' (he n (t-r)) (sub_nonneg.mpr hr'.2.le)).trans
      (hM _ (mem_range_self n))) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr'
  exact tendsto_const_nhds.smul (hx (t-r) (sub_nonneg.mpr hr'.2.le))

#print axioms fractional_limit

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
