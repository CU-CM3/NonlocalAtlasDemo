module

public import NonLocalLib.Application.H7SideAdjusted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three gradient estimates with one mesh-independent constant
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
variable (G : Grid L T V h) (O : WeakForm a L T s c F) (hc : 0 < c)
    (D : Ends L T e) (Z : Power L e k (2*s-1)) (J : Bounds a i B) (hf : 0 ≤ F)

def direct (s c : ℝ) := (slopeFactor s c)⁻¹ * singular (2*s-1)
def controlled (s c F B : ℝ) :=
  2*shiftFactor s*F*B^2 + (slopeFactor s c)⁻¹ * regular (2*s-1)
def piecewise (s F : ℝ) := 5*shiftFactor s*F

def bound (s c F B : ℝ) := max (direct s c) (max (controlled s c F B) (piecewise s F))

theorem bound_nn (hs : s ∈ Ioo (0:ℝ) 1) (hf : 0 ≤ F) : 0 ≤ bound s c F B := by
  have := shiftFactor_pos hs
  exact le_max_of_le_right (le_max_of_le_right (by unfold piecewise; positivity))

include O hc D Z J in
theorem ordinary (P : Response a i V) (f : H) :
    ‖G.rest (L.d (P.u f))‖ ≤ direct s c * h^(2*s-1-1/2) * ‖f‖ := by
  have hx := slopeFactor_pos (s:=s) ⟨by linarith [Z.order.1],O.order.2⟩ hc
  rw [O.slope hc D Z J P,map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (G.raw Z D f) (by positivity)).trans_eq
    (by unfold direct; ring)

include O hc D Z J hf in
theorem weighted_gradient (P : Response a i V) (f : H) :
    ‖G.rest (L.d (m (P.u f)))‖ ≤ controlled s c F B * h^(2*s-1) * ‖f‖ := by
  have hx := slopeFactor_pos (s:=s) ⟨by linarith [Z.order.1],O.order.2⟩ hc
  have he := shiftFactor_pos O.order
  have hh := G.size.1
  have hpow := Real.rpow_le_rpow_of_exponent_ge hh G.size.2
    (show 2*s-1 ≤ s by linarith [O.order.2])
  rw [L.product,map_add,O.slope hc D Z J P,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (add_le_add ((G.value O (P.u f)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) (exact_stability J P f)
      (norm_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_left (G.weighted Z D f) (by positivity))).trans_eq ?_
  unfold controlled
  ring

end Grid

end NonLocalLib.Application.H7.OneSided
