module

public import NonLocalLib.Application.H7FifthRough

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Both original exponents, with actual solutions, for (1.3)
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



open UnitMesh

def ConstructiveRates (hs : s ∈ Ioo (0:ℝ) 1) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ {M : ℕ} (hM : 0 < M) (τ δ α : ℝ) (N : ℕ),
    0 < α → α < 1 → 0 < τ → 1-s ≤ δ → δ < 1/2 →
    let V := elements (grid hM) (direct hs)
    let i := interval.embed hs
    let a := interval.form hs
    let h := ((M:ℝ)⁻¹)^(2*s-1+δ)
    (∀ (v f : Pivot), EllipticGraph (2*s) v f →
      ∃ (x : ℝ → Pivot) (U : ℕ → interval.domain hs),
      (∀ t, Solution (2*s) α t v x) ∧ (∀ y ∈ V, a (U 0) y = ⟪f,i y⟫) ∧
      L1Rows a i V α τ N U ∧ ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ‖x ((n:ℝ)*τ) - i (U n)‖ ≤ C*(τ*((n:ℝ)*τ)^(α-1) + h)*‖f‖) ∧
    (∀ (v : Pivot), ∃ (x : ℝ → Pivot) (U : ℕ → interval.domain hs),
      (∀ t, Solution (2*s) α t v x) ∧ (∀ y ∈ V, ⟪i (U 0),i y⟫ = ⟪v,i y⟫) ∧
      L1Rows a i V α τ N U ∧ ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ‖x ((n:ℝ)*τ) - i (U n)‖ ≤ C*(τ/((n:ℝ)*τ) + h*((n:ℝ)*τ)^(-α))*‖v‖)

omit [CompleteSpace H] in
theorem restrict_rows {U : ℕ → X} {n : ℕ} (hu : L1Rows a i V α τ N U) (hn : n ≤ N) :
    L1Rows a i V α τ n U :=
  ⟨fun j hj => hu.member j (hj.trans hn),fun j hj => hu.tested j (hj.trans_le hn)⟩

include hr
-- claim: H7-t4-1@1
/-- Simultaneous existence and both error bounds, with the same grid
solution at every step and the same constant in both classes. This is
the L1 sum in (1.3). -/
theorem constructive_rates : ConstructiveRates hs := by
  obtain ⟨C,hC,rate⟩ := domain_rates hs hr
  obtain ⟨_,_,_,O,J⟩ := physical_bounds hs hr
  refine ⟨C,hC,?_⟩
  intro M hM τ δ α N ha ha' ht _ hd
  let V := elements (grid hM) (direct hs)
  let Y := ↥(TrialSpace.image (interval.embed hs) V)
  let D : TrialSpace Y (interval.embed hs) V :=
    TrialSpace.canonical (embedding_injective O J) _
  let finite : FiniteDimensional ℝ Y :=
    finite_pivot (grid hM) (direct hs) (slope_injective O J)
  have hh := D.both_solve J ht (weight_pos ha ha' 0) N α
  constructor
  · intro v f hv
    obtain ⟨x,_,hx⟩ := solution_exists hs hr ha ha' hv
    obtain ⟨w,_,hw⟩ := (graph_iff hs hr).mp hv
    obtain ⟨U,hi,hu⟩ := (hh v w).1
    have hj := fun y hy => (hi y hy).trans (hw y)
    have hu' := (rows_equivalent ht).mpr hu
    refine ⟨x,U,hx,hj,hu',?_⟩
    intro n hn hn'
    exact (rate hM τ δ α n ha ha' ht hn hd.le).1 v f U x hv hj (restrict_rows hu' hn') (hx _)
  intro v
  obtain ⟨x,_,hx,_⟩ := rough_exists hs hr ha ha' v
  obtain ⟨U,hi,hu⟩ := (hh v 0).2
  have hu' := (rows_equivalent ht).mpr hu
  refine ⟨x,U,hx,hi,hu',?_⟩
  intro n hn hn'
  exact (rate hM τ δ α n ha ha' ht hn hd.le).2 v U x hi (restrict_rows hu' hn') (hx _)

#print axioms constructive_rates

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
