module

public import NonLocalLib.Application.H7FifthIntegrated
public import NonLocalLib.Application.H7FifthPivot
public import NonLocalLib.Application.H7FifthExtension
public import NonLocalLib.Application.H7FifthEquation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Two L1 rates in the real pivot, with no transform assumptions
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
  {Rgt : Direction i (LinearMap.id-m)} {e : H}

-- claim: H7-t4-1@1
/-- The two rates for the real weak initial-value problem and real Galerkin
rows of (1.3), without complexification or contour assumptions. -/
theorem both_real (hs : s ∈ Ioo (3/4:ℝ) 1)
    (O : Oriented a L Rgt s c F) (hc : 0 < c) (hf : 0 ≤ F) (J : Bounds a i B)
    (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (sign : ∀ u, Rgt.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℝ} (G G' : Uniform ι h)
      (V : Submodule ℝ X) (P : Response a i V) (_Q : Response a.flip i V)
      {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
      (D : TrialSpace Y i V) (τ δ α : ℝ) (n : ℕ)
      (smooth : Bool) (v : H) (Xh : ℕ → Y) (x : ℝ → H),
      G.Trial A V → G'.Trial A' V →
      0 < α → α < 1 → 0 < τ → 1 ≤ n → δ ≤ 1/2 →
      Xh 0 = RealAxis.initial D J P smooth v → D.weakRows a (b α 0) α τ n Xh →
      WeakEquation a i α ((n:ℝ)*τ) (if smooth then i (P.u v) else v) x →
      ‖x ((n:ℝ)*τ) - D.embed (Xh n)‖ ≤
      C*(τ*((n:ℝ)*τ)^(sigma smooth α-1) + h^(2*s-1+δ)*((n:ℝ)*τ)^(sigma smooth α-α))*‖v‖ := by
  let Z := SegmentL2.coords A.J
  let W := SegmentL2.axis A.J
  obtain ⟨C,hC,est⟩ := both_mild hs O hc hf J A A' sign lift Z W
  refine ⟨C,hC,?_⟩
  intro ι _ _ h G G' V P Q Y _ _ _ D τ δ α n smooth v Xh x
    trial dual ha ha' ht hn hd hi hr hx
  let T := W.complexify (i.comp (inverseMap J P))
  let U := W.complexify (i.comp (discreteMap J P))
  have X₁ : Z.Extends T (i ∘ P.u) := W.complexifies _
  have X₂ : Z.Extends U (i ∘ P.uh) := W.complexifies _
  have h₀ : W.lift (if smooth then i (P.u v) else v) = timeTerm smooth T (W.lift v) := by
    cases smooth
    · rfl
    · exact (W.extends_real X₁ (inverse_zero J P) v).symm
  have hm := W.weak_mild J X₁ hx
  rw [h₀] at hm
  have hh := est G G' V P Q D T U τ δ α n smooth v Xh _ trial dual X₁ X₂ ha ha' ht hn hd hi hr hm
  refine le_trans (le_of_eq ?_) hh
  change ‖x _ - D.embed (Xh n)‖ = ‖W.isometry (x _) - W.isometry (D.embed (Xh n))‖
  rw [← map_sub,W.isometry.norm_map]

#print axioms both_real

end NonLocalLib.Application.H7.Fifth
