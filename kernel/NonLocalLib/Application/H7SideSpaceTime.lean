module

public import NonLocalLib.Application.H7SideUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial and temporal exponents for the two one-sided data classes

Jin, Lazarov and Zhou, revised UCL manuscript (2014). The weighted elliptic
argument and the comparison of relaxation mixtures are separate derivations.
This file does not certify the omitted proof in the manuscript.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)}
    {c F : ℝ} {e : H} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open NonLocalLib.Application.H9Continue
open Direction Power
namespace UnitGrid

-- claim: H7-t4-1@1
/-- Conditional transfer for both parts of Theorem 4.1 (PDF p. 19).
Here β = 2s, the smooth branch uses f = A v and the rough branch f = v.
For smooth data this gives τ t^(α-1) + h^(β-1+δ); for rough data the
powers are τ/t + h^(β-1+δ) t^(-α). No mesh or time estimates are inputs.
The realizations of the weak problems and the transform identities (including
the positive Stieltjes measure) must still be justified for (4.1) and (4.6). -/
theorem both_rates (hs : s ∈ Ioo (3/4:ℝ) 1)
    (O : Oriented a L Rgt s c F) (hc : 0 < c) (hf : 0 ≤ F) (J : Bounds a i B)
    (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (sign : ∀ u, Rgt.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v)
    (Z : Coordinates H E) :
    ∃ θ C : ℝ, π/2 < θ ∧ θ < π ∧ 0 ≤ C ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℝ} (G G' : Uniform ι h)
      (V : Submodule ℝ X) (P : Response a i V) (_Q : Response a.flip i V)
      (T U : E →ₗ[ℂ] E) (μ : Measure ℝ) (t τ δ α : ℝ) (smooth : Bool) (f g err : E)
      (M N Y : ℂ → E), G.Trial A V → G'.Trial A' V →
      Z.Extends T (i ∘ P.u) → Z.Extends U (i ∘ P.uh) →
      0 < α → α < 1 → 0 < τ → τ ≤ t → δ ≤ 1/2 →
      Inversion T U f g M N Y μ smooth (B^2) τ t (cutoffRadius τ θ) θ α err →
      ‖err‖ ≤ C*(τ*t^(sigma smooth α-1) + h^(2*s-1+δ)*t^(sigma smooth α-α))*‖f‖ := by
  have h₁ : 0 ≤ uniformCost s c F B :=
    spatialCost_nn ⟨by linarith [hs.1],hs.2⟩ hc hf (enlarge J s c F).nonneg
  have h₂ : 1 ≤ B^2 := by nlinarith [J.one]
  obtain ⟨θ,C,l,r,hC,b⟩ := uniform_inversion E _ h₁ h₂
  refine ⟨θ,C,l,r,hC,?_⟩
  intro ι _ _ h G G' V P Q T U μ t τ δ α smooth f g err M N Y
    trial dual X₁ X₂ ha ha' ht hτ hd inv
  have z := inverse_error hs O hc hf J A A' sign lift G G' trial dual P Q hd
  have w := Z.angles J X₁ X₂
  have p : 0 ≤ h^(2*s-1+δ) := Real.rpow_nonneg G.size.1.le _
  exact b T U μ t τ _ α smooth f g err M N Y ha ha' ht hτ p w.1 w.2
    (Z.transfer X₁ X₂ (mul_nonneg h₁ p) z) inv

#print axioms both_rates

end UnitGrid

end NonLocalLib.Application.H7.OneSided
