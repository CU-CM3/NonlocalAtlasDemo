module

public import NonLocalLib.Application.H7SideLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control the mesh residuals of both terms of the corrected gradient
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
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}

namespace Grid
variable (G : Grid L T V h)

def singular (p : ℝ) := 2*edgeFactor p+4/p

def regular (p : ℝ) := 4+6/p

theorem raw (Z : Power L e k p) (D : Ends L T e) (f : H) :
    ‖G.rest (adjusted L.S p e k f)‖ ≤ singular p * h^(p-1/2) * ‖f‖ := by
  have hp := Z.range.1
  have hh := G.size.1
  rw [adjusted,map_sub,map_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  have he := G.edge Z
  have hf := G.front ⟨hp,Z.order.2.le⟩ f
  have hle := Real.rpow_le_rpow_of_exponent_ge hh G.size.2
    (show p-1/2 ≤ p by linarith)
  refine (add_le_add (mul_le_mul (coeff_bound D hp f) he (norm_nonneg _) (norm_nonneg _))
    (hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
      (by positivity)) (norm_nonneg _)))).trans_eq ?_
  unfold singular
  ring

theorem weighted (Z : Power L e k p) (D : Ends L T e) (f : H) :
    ‖G.rest (L.x (adjusted L.S p e k f))‖ ≤ regular p * h^p * ‖f‖ := by
  have hp := Z.range.1
  rw [adjusted,map_sub,map_smul,map_sub,map_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul (coeff_bound D hp f) (G.edge_weight Z D)
    (norm_nonneg _) (norm_nonneg _)) (G.weight_front ⟨hp,Z.order.2.le⟩ f)).trans_eq ?_
  unfold regular
  ring

omit [CompleteSpace H] in
theorem exact_stability (J : Bounds a i B) (P : Response a i V) (f : H) :
    ‖P.u f‖ ≤ B^2 * ‖f‖ := by
  have hb := J.nonneg
  rcases (norm_nonneg (P.u f)).eq_or_lt with h|h
  · rw [← h]
    positivity
  apply (mul_le_mul_iff_left₀ h).mp
  rw [← sq]
  refine (J.lower _).trans ?_
  rw [P.weak]
  refine (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (J.incl _) (norm_nonneg _))) hb).trans_eq ?_
  ring

end Grid

end NonLocalLib.Application.H7.OneSided
