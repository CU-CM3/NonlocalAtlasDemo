module

public import NonLocalLib.Application.H7FifthContractive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Continuous dependence of the integrated solution on rough data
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



variable {x y : ℝ → Pivot} {v w : Pivot}

theorem real_difference (ha : 0 < α) (ht : 0 < t) (hx : ContinuousOn x (Icc 0 t))
    (hy : ContinuousOn y (Icc 0 t)) :
    realFractional α (fun r => x r - y r) t = realFractional α x t - realFractional α y t := by
  let W := SegmentL2.axis (direct (s := 1/2) ⟨by norm_num,by norm_num⟩).J
  apply W.isometry.injective
  rw [map_sub]
  change W.lift (realFractional _ _ _) = W.lift (realFractional α x t) - W.lift (realFractional α y t)
  rw [W.frac_real,W.frac_real,W.frac_real]
  have h : ∀ r, W.lift (x r - y r) = W.lift (x r)-W.lift (y r) := fun _ => W.linear.map_sub _ _
  simp only [h]
  exact frac_sub_on ha ht (W.isometry.continuous.comp_continuousOn hx)
    (W.isometry.continuous.comp_continuousOn hy)

include hs hr
theorem sub_solution (ha : 0 < α) (hx : Solution (2*s) α t v x)
    (hy : Solution (2*s) α t w y) :
    Solution (2*s) α t (v-w) (fun r => x r - y r) := by
  obtain ⟨_,_,_,_,J⟩ := physical_bounds hs hr
  refine ⟨hx.cont.sub hy.cont,by rw [hx.trace,hy.trace],?_⟩
  intro r hr'
  have hm := Icc_subset_Icc (a₁ := (0:ℝ)) le_rfl hr'.2
  apply (invert_weak hs hr J).mpr
  rw [show v - w - (x r - y r) = v-x r - (w-y r) by abel,map_sub,
    (invert_weak hs hr J).mp (hx.law r hr'),(invert_weak hs hr J).mp (hy.law r hr')]
  exact (real_difference ha hr'.1 (hx.cont.mono hm) (hy.cont.mono hm)).symm

theorem dependence (ha : 0 < α) (ha' : α < 1)
    (hx : Solution (2*s) α t v x) (hy : Solution (2*s) α t w y) (ht : 0 ≤ t) :
    dist (x t) (y t) ≤ dist v w := by
  rw [dist_eq_norm,dist_eq_norm]
  exact contractive hs hr ha ha' (sub_solution hs hr ha hx hy) ht

#print axioms dependence

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
