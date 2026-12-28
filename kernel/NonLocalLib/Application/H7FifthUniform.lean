module

public import NonLocalLib.Application.H7FifthVariational
public import NonLocalLib.Application.H7FifthReversal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Error estimates on the concrete uniform partition of the unit interval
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
variable {Z : Coordinates H E} {P : Response a i V}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}


open UnitMesh

-- claim: H7-t4-1@1
/-- Both estimates on the actual uniform (1/N)-mesh with piecewise
constant derivatives. Uses the normalization of the L1 equation in (1.3).
No mesh, trial coordinates, projection, response maps or transform data
are supplied by the caller. -/
theorem uniform_weak (hs : s ∈ Ioo (3/4:ℝ) 1)
    (O : Oriented a L Rgt s c F) (hc : 0 < c) (hf : 0 ≤ F) (J : Bounds a i B)
    (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (sign : ∀ u, Rgt.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v) :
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
          C*(τ/((n:ℝ)*τ) + ((N:ℝ)⁻¹)^(2*s-1+δ)*((n:ℝ)*τ)^(-α))*‖v‖) := by
  obtain ⟨C,hC,est⟩ := both_weak hs O hc hf J A A' sign lift
  refine ⟨C,hC,?_⟩
  intro N hN τ δ α n ha ha' ht hn hd
  let G := grid hN
  let V := elements G A
  let D := TrialSpace.canonical (embedding_injective O J) V
  let hh := finite_pivot G A (slope_injective O J)
  have h := est G G V D τ δ α n (trial G A) (dual_trial A A' O.paired hN sign) ha ha' ht hn hd
  constructor
  · intro u f U x hu hi hr he
    have h₁ := h.1 u f (D.coordinates U) x hu (D.projected_ritz J hr hi) (D.projected_rows hr) he
    rw [TrialSpace.coordinates,D.recover_pivot (hr.member n le_rfl)] at h₁
    exact h₁
  · intro v U x hi hr he
    have h₂ := h.2 v (D.coordinates U) x (D.projected_pivot hi) (D.projected_rows hr) he
    rw [TrialSpace.coordinates,D.recover_pivot (hr.member n le_rfl)] at h₂
    exact h₂

#print axioms uniform_weak

end NonLocalLib.Application.H7.Fifth
