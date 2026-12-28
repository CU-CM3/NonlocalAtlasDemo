module

public import NonLocalLib.Application.H7FifthReconstruction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Two L1 rates for every continuous integrated solution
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
variable [CompleteSpace E]

variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e : H}

-- claim: H7-t4-1@1
/-- The two rates under the integrated evolution law, for the L1
normalization in (1.3). No time transform identities are assumed. -/
theorem both_mild (hs : s ∈ Ioo (3/4:ℝ) 1)
    (O : Oriented a L Rgt s c F) (hc : 0 < c) (hf : 0 ≤ F) (J : Bounds a i B)
    (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (sign : ∀ u, Rgt.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v)
    (Z : Coordinates H E) (W : RealAxis Z) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℝ} (G G' : Uniform ι h)
      (V : Submodule ℝ X) (P : Response a i V) (_Q : Response a.flip i V)
      {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
      (D : TrialSpace Y i V) (T U : E →ₗ[ℂ] E) (τ δ α : ℝ) (n : ℕ)
      (smooth : Bool) (v : H) (Xh : ℕ → Y) (x : ℝ → E),
      G.Trial A V → G'.Trial A' V → Z.Extends T (i ∘ P.u) → Z.Extends U (i ∘ P.uh) →
      0 < α → α < 1 → 0 < τ → 1 ≤ n → δ ≤ 1/2 →
      Xh 0 = RealAxis.initial D J P smooth v → D.weakRows a (b α 0) α τ n Xh →
      Mild T α ((n:ℝ)*τ) (timeTerm smooth T (W.lift v)) x →
      ‖x ((n:ℝ)*τ) - W.trial D (Xh n)‖ ≤
      C*(τ*((n:ℝ)*τ)^(sigma smooth α-1) + h^(2*s-1+δ)*((n:ℝ)*τ)^(sigma smooth α-α))*‖v‖ := by
  have h₁ : 0 ≤ uniformCost s c F B :=
    spatialCost_nn ⟨by linarith [hs.1],hs.2⟩ hc hf (enlarge J s c F).nonneg
  have h₂ : 1 ≤ B^2 := by nlinarith [J.one]
  obtain ⟨d,θ,N⟩ := narrow_exists h₂
  obtain ⟨b,hb,clk⟩ := clock_bound
  refine ⟨_,contour_nonneg N hb (uniformCost s c F B),?_⟩
  intro ι _ _ h G G' V P Q Y _ _ _ D T U τ δ α n smooth v Xh x
    trial dual X₁ X₂ ha ha' ht hn hd hi hr hx
  have z := inverse_error hs O hc hf J A A' sign lift G G' trial dual P Q hd
  have w := Z.angles J X₁ X₂
  have p : 0 ≤ h^(2*s-1+δ) := Real.rpow_nonneg G.size.1.le _
  have hτ : τ ≤ (n:ℝ)*τ := le_mul_of_one_le_left ht.le (by exact_mod_cast hn)
  have hp := ht.trans_le hτ
  have hl : τ*((n:ℝ)*τ)⁻¹ ≤ π := by
    rw [← div_eq_mul_inv]
    exact ((div_le_one hp).mpr hτ).trans (by linarith [pi_gt_three])
  have sc := cutoff_sector ht (inv_pos.mpr hp) hl N.angle N.limit
  rw [Mild.reconstruct N ha ha' w.1 hp hx,← W.difference_error D J N sc ha ha' w.1 w.2 rfl X₂ hi hr]
  simpa only [W.norm_lift] using contour_estimate N hb clk h₁ ha ha' ht hτ p w.1 w.2
    (Z.transfer X₁ X₂ (mul_nonneg h₁ p) z) (W.project D v) smooth

#print axioms both_mild

end NonLocalLib.Application.H7.Fifth
