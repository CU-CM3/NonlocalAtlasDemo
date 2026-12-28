module

public import NonLocalLib.Application.H7FifthConvergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Existence and uniqueness of the integrated evolution for arbitrary real L² initial values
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

-- claim: H7-t4-1@1
/-- All initial values in the real L² pivot have a continuous solution.
Its restriction to each nonnegative time interval is unique. -/
theorem rough_exists (ha : 0 < α) (ha' : α < 1) (v : Pivot) :
    ∃ x : ℝ → Pivot, Continuous x ∧ (∀ t, Solution (2*s) α t v x) ∧
    ∀ t, ∀ y : ℝ → Pivot, Solution (2*s) α t v y → EqOn y x (Icc 0 t) := by
  obtain ⟨u,y,x,h,hy,he,hc,hx⟩ := approximation hs hr ha ha' v
  obtain ⟨B,_,_,_,J⟩ := physical_bounds hs hr
  let P := elliptic hs hr
  let L := (interval.embed hs).comp (inverseMap J P)
  have hL : Continuous L := by
    refine (L.mkContinuous (B*(B^2)) ?_).continuous
    intro f
    rw [mul_assoc]
    exact (J.incl (P.u f)).trans
      (mul_le_mul_of_nonneg_left (Grid.exact_stability J P f) J.nonneg)
  have hi : x 0 = v := by
    have hh := hx 0 le_rfl
    simp only [fun n => (he n 0).trace] at hh
    exact tendsto_nhds_unique hh h
  have hsln (t : ℝ) : Solution (2*s) α t v x := by
    refine ⟨hc.continuousOn,hi,?_⟩
    intro r hr'
    apply (invert_weak hs hr J).mpr
    have h₁ := (hL.tendsto _).comp (h.sub (hx r hr'.1.le))
    have h₂ := fractional_limit hs hr ha ha' h hy he hx hr'.1
    apply tendsto_nhds_unique h₁
    apply h₂.congr'
    filter_upwards with n
    exact ((invert_weak hs hr J).mp ((he n t).law r hr')).symm
  refine ⟨x,hc,hsln,?_⟩
  intro t z hz r hr'
  have hz' : Solution (2*s) α r v z :=
    ⟨hz.cont.mono (Icc_subset_Icc le_rfl hr'.2),hz.trace,
      fun _ hq => hz.law _ (Ioc_subset_Ioc le_rfl hr'.2 hq)⟩
  exact dist_le_zero.mp ((dependence hs hr ha ha' hz' (hsln r) hr'.1).trans_eq (dist_self v))

#print axioms rough_exists

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
