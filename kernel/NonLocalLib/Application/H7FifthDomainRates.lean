module

public import NonLocalLib.Application.H7FifthSolutions
public import NonLocalLib.Application.H7FifthL1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Both L1 data classes with the explicit operator domain of (4.4)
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

/-- The uniform estimates on primitives of mean-zero slopes. Trial fields
use the constructed coordinates. The initial values and time trajectory are
in L², with no assumed time or space transform identities. -/
def DomainRates (hs : s ∈ Ioo (0:ℝ) 1) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ {N : ℕ} (hN : 0 < N) (τ δ α : ℝ) (n : ℕ),
    0 < α → α < 1 → 0 < τ → 1 ≤ n → δ ≤ 1/2 →
    let V := elements (grid hN) (direct hs)
    let i := interval.embed hs
    let a := interval.form hs
    (∀ (v f : Pivot) (U : ℕ → interval.domain hs) (x : ℝ → Pivot),
      EllipticGraph (2*s) v f → (∀ y ∈ V, a (U 0) y = ⟪f,i y⟫) →
      L1Rows a i V α τ n U → Solution (2*s) α ((n:ℝ)*τ) v x →
      ‖x ((n:ℝ)*τ) - i (U n)‖ ≤ C*(τ*((n:ℝ)*τ)^(α-1) + ((N:ℝ)⁻¹)^(2*s-1+δ))*‖f‖) ∧
    (∀ (v : Pivot) (U : ℕ → interval.domain hs) (x : ℝ → Pivot),
      (∀ y ∈ V, ⟪i (U 0),i y⟫ = ⟪v,i y⟫) → L1Rows a i V α τ n U →
      Solution (2*s) α ((n:ℝ)*τ) v x →
      ‖x ((n:ℝ)*τ) - i (U n)‖ ≤
        C*(τ/((n:ℝ)*τ) + ((N:ℝ)⁻¹)^(2*s-1+δ)*((n:ℝ)*τ)^(-α))*‖v‖)

include hr in
-- claim: H7-t4-1@1
/-- The domain formula identifies the continuous integrated evolution and
the initial graph for smooth data. The time derivative is the L1 sum of
backward increments in (1.3). This theorem concerns that normalization. -/
theorem domain_rates : DomainRates hs := by
  obtain ⟨C,hC,h⟩ := actual_interval hs hr
  refine ⟨C,hC,?_⟩
  intro N hN τ δ α n ha ha' ht hn hd
  obtain ⟨h₁,h₂⟩ := h hN τ δ α n ha ha' ht hn hd
  constructor
  · intro v f U x hv hi hu hx
    obtain ⟨u,rfl,he⟩ := (graph_iff hs hr).mp hv
    exact h₁ u f U x he (fun y hy => (hi y hy).trans (he y).symm)
      ((rows_equivalent ht).mp hu) ((weak_iff_solution hs hr).mpr hx)
  · intro v U x hi hu hx
    exact h₂ v U x hi ((rows_equivalent ht).mp hu) ((weak_iff_solution hs hr).mpr hx)

#print axioms domain_rates

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
