module

public import NonLocalLib.Application.H7FifthInverses
public import NonLocalLib.Application.H7FifthMild

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The real weak time equation and its complexification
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


def realFractional (α : ℝ) (x : ℝ → H) (t : ℝ) :=
  ∫ r in Ioo 0 t, (r^(α-1) / Real.Gamma α) • x (t-r)

/-- Real initial-value weak equation with the fractional integral in the
test space. No strong elliptic derivative of a rough initial value occurs. -/
structure WeakEquation (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (i : X →ₗ[ℝ] H)
    (α t : ℝ) (v : H) (x : ℝ → H) : Prop where
  cont : ContinuousOn x (Icc 0 t)
  trace : x 0 = v
  weak : ∀ r ∈ Ioc 0 t, ∃ w, i w = realFractional α x r ∧ ∀ y, a w y = ⟪v-x r,i y⟫

namespace RealAxis
variable (W : RealAxis Z)

def isometry : H →ₗᵢ[ℝ] E := ⟨W.linear,W.norm_lift⟩

variable [CompleteSpace H] [CompleteSpace E]

theorem frac_real (α t : ℝ) (x : ℝ → H) :
    W.lift (realFractional α x t) = fracI α (fun s => W.lift (x s)) t := by
  rw [realFractional,fracI]
  change W.isometry _ = _
  rw [← W.isometry.integral_comp_comm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [map_smul,← Complex.coe_smul,Complex.ofReal_div,gamma_pos _ hr.1]
  rfl

theorem weak_mild (J : Bounds a i B) (hT : Z.Extends T (i ∘ P.u))
    {v : H} {x : ℝ → H} (he : WeakEquation a i α t v x) :
    Mild T α t (W.lift v) (fun r => W.lift (x r)) := by
  refine ⟨W.isometry.continuous.comp_continuousOn he.cont,by rw [he.trace],?_⟩
  intro r hr
  obtain ⟨w,hw,h⟩ := he.weak r hr
  change T (W.linear v - W.linear (x r)) = _
  rw [← map_sub,← W.frac_real]
  change T (W.lift (v-x r)) = _
  rw [W.extends_real hT (inverse_zero J P),Function.comp_apply,weak_unique J P _ h,hw]

#print axioms weak_mild

end RealAxis

end NonLocalLib.Application.H7.Fifth
