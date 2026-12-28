module

public import NonLocalLib.Application.H7FifthDifferences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Uniform convergence from strong data at all nonnegative times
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
theorem approximation (ha : 0 < α) (ha' : α < 1) (v : Pivot) :
    ∃ (u : ℕ → Pivot) (y : ℕ → ℝ → Pivot) (x : ℝ → Pivot),
      Tendsto u atTop (𝓝 v) ∧ (∀ n, Continuous (y n)) ∧
      (∀ n t, Solution (2*s) α t (u n) (y n)) ∧ Continuous x ∧
      (∀ r, 0 ≤ r → Tendsto (fun n => y n r) atTop (𝓝 (x r))) := by
  obtain ⟨u,hu,h⟩ := mem_closure_iff_seq_limit.mp (dense_solves hs hr v)
  have ex : ∀ n : ℕ, ∃ y, Continuous y ∧ ∀ t, Solution (2*s) α t (u n) y := by
    intro n
    obtain ⟨f,hf⟩ := hu n
    rw [← hf]
    exact solution_exists hs hr ha ha' (elliptic_spec hs hr f)
  choose y hy he using ex
  let z (n : ℕ) (r : ℝ) := y n (max 0 r)
  have bound (m n : ℕ) (r : ℝ) : dist (z m r) (z n r) ≤ dist (u m) (u n) :=
    dependence hs hr (t := max 0 r) (x := y m) (y := y n) ha ha' (he m (max 0 r)) (he n (max 0 r)) (le_max_left _ _)
  have hc (r : ℝ) : CauchySeq (fun n => z n r) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq ε hε
    exact ⟨N,fun m hm n hn => (bound m n r).trans_lt (hN m hm n hn)⟩
  choose x hx using fun r => cauchySeq_tendsto_of_complete (hc r)
  have hz : TendstoUniformly z x atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
    intro r
    rw [dist_comm] at hn
    exact lt_of_le_of_lt (le_of_tendsto_of_tendsto ((hx r).dist tendsto_const_nhds)
      (h.dist tendsto_const_nhds) (Eventually.of_forall (fun m => bound m n r))) hn
  refine ⟨u,y,x,h,hy,he,hz.continuous ((Eventually.of_forall (fun n =>
    (hy n).comp ((continuous_const (y := (0:ℝ))).max continuous_id'))).frequently),?_⟩
  intro r hr'
  simpa only [z,max_eq_right hr'] using hx r

#print axioms approximation

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
