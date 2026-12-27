module

public import NonLocalLib.Application.H7SideEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derive the singular plus regular gradient of the exact weak solution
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

open Power

theorem WeakForm.slope (O : WeakForm a L T s c F) (hc : 0 < c)
    (D : Ends L T e) (Z : Power L e k (2*s-1)) (J : Bounds a i B)
    (P : Response a i V) (f : H) :
    L.d (P.u f) = (slopeFactor s c)⁻¹ • adjusted L.S (2*s-1) e k f := by
  have hs : s ∈ Ioo (3/4:ℝ) 1 := ⟨by linarith [Z.order.1],O.order.2⟩
  have hx := slopeFactor_pos hs hc
  obtain ⟨u,hu⟩ := D.lift ((slopeFactor s c)⁻¹ • adjusted L.S (2*s-1) e k f)
    (by rw [real_inner_smul_left,Z.adjust_zero,mul_zero])
  rw [← hu]
  apply congrArg L.d
  apply WeakForm.identify J P
  intro v
  rw [O.derivative D,O.load D,hu,L.S.potential_smul (sub_pos.mpr Z.order.2),
    Z.adjust_integral,real_inner_smul_left,real_inner_smul_left,inner_sub_left,
    real_inner_smul_left,real_inner_comm _ e,D.zero,mul_zero,zero_sub]
  unfold slopeFactor at *
  field_simp
  rw [mul_div_cancel_left₀ _ hx.ne']

omit [CompleteSpace H] in
theorem WeakForm.energy (O : WeakForm a L T s c F) (J : Bounds a i B)
    (hc : 0 < c) (hf : 0 ≤ F) (u : X) :
    ‖u‖ ≤ (B*c*F)*‖L.frac O.order.2 u‖ := by
  have hb := J.nonneg
  rcases (norm_nonneg u).eq_or_lt with h|h
  · rw [← h]
    positivity
  apply (mul_le_mul_iff_left₀ h).mp
  rw [← sq]
  refine (J.lower _).trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hb).trans ?_)
  rw [O.pairing,abs_mul,abs_neg,abs_of_pos hc]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (O.right _) (norm_nonneg _))) hc.le) hb)
  exact le_of_eq (by ring)

#print axioms WeakForm.slope

end NonLocalLib.Application.H7.OneSided
