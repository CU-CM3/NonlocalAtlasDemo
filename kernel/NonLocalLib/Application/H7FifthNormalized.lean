module

public import NonLocalLib.Application.H7FifthForm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Error rates deduced directly from the one-sided fractional pairing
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


open UnitMesh

/-- The two conclusions with uniform cells and the tested L1 time history.
The exponent s here is half of the spatial order. -/
def Estimates (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (A : Reading L Rgt e) (s : ℝ) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ} (hN : 0 < N) (τ δ α : ℝ) (n : ℕ),
      0 < α → α < 1 → 0 < τ → 1 ≤ n → δ ≤ 1/2 →
      let V := elements (grid hN) A
      (∀ (u : X) (f : H) (U : ℕ → X) (x : ℝ → H),
        (∀ y, a u y = ⟪f,i y⟫) → (∀ y ∈ V, a (U 0) y = a u y) →
        VariationalRows a i V (b α 0) α τ n U → WeakEquation a i α ((n:ℝ)*τ) (i u) x →
        ‖x ((n:ℝ)*τ) - i (U n)‖ ≤ C*(τ*((n:ℝ)*τ)^(α-1) + ((N:ℝ)⁻¹)^(2*s-1+δ))*‖f‖) ∧
      (∀ (v : H) (U : ℕ → X) (x : ℝ → H),
        (∀ y ∈ V, ⟪i (U 0),i y⟫ = ⟪v,i y⟫) → VariationalRows a i V (b α 0) α τ n U →
        WeakEquation a i α ((n:ℝ)*τ) v x →
        ‖x ((n:ℝ)*τ) - i (U n)‖ ≤
          C*(τ/((n:ℝ)*τ) + ((N:ℝ)⁻¹)^(2*s-1+δ)*((n:ℝ)*τ)^(-α))*‖v‖)

-- claim: H7-t4-1@1
/-- No boundedness or coercivity premises are needed once the energy norm
is chosen as the norm of the one-sided fractional derivative. -/
theorem estimates_of_pairing (hs : s ∈ Ioo (3/4:ℝ) 1) (hc : 0 < c)
    (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (P : L.S.Paired Rgt.S) (sign : ∀ u, Rgt.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v)
    (h : Energy.Pairing a L Rgt hs.2 c) (hn : ∀ u, ‖u‖ = ‖L.frac hs.2 u‖)
    (hx : ∀ u v, ⟪L.x u,v⟫ + ⟪u,Rgt.x v⟫ = ⟪u,v⟫) : Estimates a A s := by
  obtain ⟨_,_,hf,O,J⟩ := Energy.form_bounds A A'
    (show s ∈ Ioo (1/2:ℝ) 1 from ⟨by linarith [hs.1],hs.2⟩) hc P sign h hn hx
  exact uniform_weak hs O hc hf J A A' sign lift

#print axioms estimates_of_pairing

end NonLocalLib.Application.H7.Fifth
