module

public import NonLocalLib.Application.H7SidePhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical range of both complexified solution operators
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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {C D K M r t τ : ℝ}
variable {P : Response a i V}

/-- A complexification with real and imaginary coordinates in the original pivot. -/
structure Coordinates (H E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  x : E →+ H
  y : E →+ H
  re : ∀ f g, (inner ℂ f g).re = ⟪x f,x g⟫ + ⟪y f,y g⟫
  im : ∀ f g, (inner ℂ f g).im = ⟪x f,y g⟫ - ⟪y f,x g⟫

def Sectorial (T : E →ₗ[ℂ] E) (K : ℝ) : Prop :=
  ∀ f, |(inner ℂ (T f) f).im| ≤ K * (inner ℂ (T f) f).re

namespace Coordinates
variable (A : Coordinates H E)

theorem size (f : E) : ‖f‖^2 = ‖A.x f‖^2 + ‖A.y f‖^2 := by
  have hf := A.re f f
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,inner_self_eq_norm_sq_to_K] at hf
  simpa [sq,Complex.mul_re] using hf

def Extends (T : E →ₗ[ℂ] E) (S : H → H) : Prop :=
  ∀ f, A.x (T f) = S (A.x f) ∧ A.y (T f) = S (A.y f)

theorem angle {S : H → X} (J : Bounds a i B)
    (L : A.Extends T (i ∘ S)) (eq : ∀ f g, a (S f) (S g) = ⟪f,i (S g)⟫) :
    Sectorial T (B^2) := by
  intro f
  rw [A.im,A.re,(L f).1,(L f).2]
  simp only [Function.comp_apply]
  rw [real_inner_comm (A.y f) (i (S (A.x f))),real_inner_comm (A.x f) (i (S (A.y f))),
    real_inner_comm (A.x f) (i (S (A.x f))),real_inner_comm (A.y f) (i (S (A.y f))),
    ← eq,← eq,← eq,← eq]
  refine (abs_sub _ _).trans ((add_le_add (J.upper _ _) (J.upper _ _)).trans ?_)
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (J.lower (S (A.x f))) (J.lower (S (A.y f)))) J.nonneg
  nlinarith [mul_nonneg J.nonneg (sq_nonneg (‖S (A.x f)‖ - ‖S (A.y f)‖))]

theorem angles (J : Bounds a i B) (L : A.Extends T (i ∘ P.u))
    (N : A.Extends U (i ∘ P.uh)) : Sectorial T (B^2) ∧ Sectorial U (B^2) :=
  ⟨A.angle J L (fun f _ => P.weak f _), A.angle J N (fun f g => P.test f _ (P.member g))⟩

theorem transfer (L : A.Extends T (i ∘ P.u)) (N : A.Extends U (i ∘ P.uh))
    (hC : 0 ≤ C) (h : Estimate P C) (f : E) : ‖T f-U f‖ ≤ C*‖f‖ := by
  have aux (y : H) := pow_le_pow_left₀ (norm_nonneg _) (h y) 2
  simp only [Response.err,map_sub,mul_pow] at aux
  apply le_of_sq_le_sq _ (by positivity)
  rw [A.size,map_sub,map_sub,(L f).1,(L f).2,(N f).1,(N f).2,mul_pow,A.size f,mul_add]
  exact add_le_add (aux _) (aux _)

end Coordinates

end NonLocalLib.Application.H7.OneSided
