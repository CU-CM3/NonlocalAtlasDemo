module

public import NonLocalLib.Application.H7SideLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convert derivative residuals into the energy approximation rates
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

def factor (s c F B : ℝ) := B*c*F*(4/(1-s))*bound s c F B

theorem factor_nn (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hf : 0 ≤ F) (hb : 0 ≤ B) :
    0 ≤ factor s c F B := by
  have := bound_nn (B:=B) (c:=c) hs hf
  have := sub_pos.mpr hs.2
  unfold factor
  positivity

include G O hc J hf in
theorem transfer {u : X} {C : ℝ} (hc' : C ≤ bound s c F B) (hz : 0 ≤ z)
    (he : ‖G.rest (L.d u)‖ ≤ C*h^r*z) :
    near V u (factor s c F B*h^(1-s+r)*z) := by
  obtain ⟨w,hw,hc₀⟩ := G.interpolate u
  have hb := J.nonneg
  have hh := G.size.1
  have hs := sub_pos.mpr O.order.2
  have h₁ : G.rest (L.d (u-w)) = L.d (u-w) := by rw [hc₀,G.stable]
  have h₂ : ‖L.d (u-w)‖ ≤ bound s c F B * h^r * z := by
    rw [hc₀]
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc' (by positivity)) hz)
  refine ⟨w,hw,(O.energy J hc hf _).trans ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left ((G.fractional_error O _ h₁).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) (by positivity))
  rw [factor,Real.rpow_add hh]
  exact le_of_eq (by ring)

include G O hc D Z J hf in
theorem accuracy (P : Response a i V) :
    Accuracy P m (factor s c F B*h^(s-1/2)) (factor s c F B*h^s) where
  ordinary f := by
    have he := G.transfer O hc J hf (le_max_left _ _) (norm_nonneg f) (G.ordinary O hc D Z J P f)
    rw [show 1-s+(2*s-1-1/2) = s-1/2 by ring] at he
    exact he
  weighted f := by
    have he := G.transfer O hc J hf (le_max_of_le_right (le_max_left _ _)) (norm_nonneg f)
      (G.weighted_gradient O hc D Z J hf P f)
    rw [show 1-s+(2*s-1) = s by ring] at he
    exact he
  product v hv := by
    have he := G.transfer O hc J hf (le_max_of_le_right (le_max_right _ _)) (norm_nonneg v)
      (G.trial_product O hf hv)
    rw [show 1-s+(2*s-1) = s by ring] at he
    exact he

#print axioms accuracy

end Grid

end NonLocalLib.Application.H7.OneSided
