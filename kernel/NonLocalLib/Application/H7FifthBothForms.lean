module

public import NonLocalLib.Application.H7FifthRealErrors
public import NonLocalLib.Application.H7FifthElliptic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Smooth and rough error estimates directly in the real weak formulation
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


-- claim: H7-t4-1@1
/-- The two estimates for the real homogeneous weak equation and the
Galerkin rows with L1 weights of (1.3), using the actual Ritz and pivot
projection rules. The interval representation, boundedness, and coercivity
are still spatial assumptions. -/
theorem both_weak (hs : s ∈ Ioo (3/4:ℝ) 1)
    (O : Oriented a L Rgt s c F) (hc : 0 < c) (hf : 0 ≤ F) (J : Bounds a i B)
    (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (sign : ∀ u, Rgt.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℝ} (G G' : Uniform ι h)
      (V : Submodule ℝ X)
      {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
      (D : TrialSpace Y i V) (τ δ α : ℝ) (n : ℕ),
      G.Trial A V → G'.Trial A' V →
      0 < α → α < 1 → 0 < τ → 1 ≤ n → δ ≤ 1/2 →
      (∀ (u : X) (f : H) (U : ℕ → Y) (x : ℝ → H),
        (∀ y, a u y = ⟪f,i y⟫) → U 0 = D.ritz J u →
        D.weakRows a (b α 0) α τ n U → WeakEquation a i α ((n:ℝ)*τ) (i u) x →
        ‖x ((n:ℝ)*τ) - D.embed (U n)‖ ≤ C*(τ*((n:ℝ)*τ)^(α-1) + h^(2*s-1+δ))*‖f‖) ∧
      (∀ (v : H) (U : ℕ → Y) (x : ℝ → H),
        U 0 = D.project v → D.weakRows a (b α 0) α τ n U →
        WeakEquation a i α ((n:ℝ)*τ) v x →
        ‖x ((n:ℝ)*τ) - D.embed (U n)‖ ≤
          C*(τ/((n:ℝ)*τ) + h^(2*s-1+δ)*((n:ℝ)*τ)^(-α))*‖v‖) := by
  obtain ⟨C,hC,est⟩ := both_real hs O hc hf J A A' sign lift
  refine ⟨C,hC,?_⟩
  intro ι _ _ h G G' V Y _ _ _ D τ δ α n trial dual ha ha' ht hn hd
  obtain ⟨⟨P⟩,⟨Q⟩⟩ := responses_exist hs O hc J A A' sign lift D
  constructor
  · intro u f U x hu hi hr he
    have hp := weak_unique J P _ hu
    have hm := est G G' V P Q D τ δ α n true f U x trial dual ha ha' ht hn hd
    simp only [RealAxis.initial,↓reduceIte,hp,sigma,sub_self,Real.rpow_zero,mul_one] at hm
    exact hm hi hr he
  · intro v U x hi hr he
    have hm := est G G' V P Q D τ δ α n false v U x trial dual ha ha' ht hn hd hi hr he
    simpa only [sigma,Bool.false_eq_true,↓reduceIte,zero_sub,Real.rpow_neg_one,div_eq_mul_inv] using hm

#print axioms both_weak

end NonLocalLib.Application.H7.Fifth
