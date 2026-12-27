module

public import NonLocalLib.Application.H7SideApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ordinary duality bound and exchange of the two error operators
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
variable {P : Response a i V} {D : Response a.flip i V} {C : ℝ}

def Estimate (P : Response a i V) (C : ℝ) : Prop :=
  ∀ f, ‖i (P.err f)‖ ≤ C*‖f‖

theorem inner_estimate {x : H} (hc : 0 ≤ C)
    (h : ∀ y, |⟪x,y⟫| ≤ C * ‖y‖) : ‖x‖ ≤ C := by
  rcases (norm_nonneg x).eq_or_lt with h₀|h₀
  · exact h₀.symm.le.trans hc
  apply (mul_le_mul_iff_left₀ h₀).mp
  rw [← sq,← real_inner_self_eq_norm_sq]
  exact (le_abs_self _).trans (h x)

theorem Estimate.weaken {C' : ℝ} (h : Estimate P C) (hle : C ≤ C') : Estimate P C' :=
  fun f => (h f).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

theorem Estimate.dual (h : Estimate P C) (hc : 0 ≤ C) (D : Response a.flip i V) :
    Estimate D C := by
  intro g
  apply inner_estimate (by positivity)
  intro f
  rw [real_inner_comm,P.cancel D f g |>.symm]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (h f) (norm_nonneg _)).trans_eq (by ring))

theorem basic (K : Bounds a i B) (L : Accuracy P m R W) {q : X →ₗ[ℝ] X}
    (J : Accuracy D q R W) :
    Estimate P (B * (B^2 * R)^2) := by
  intro f
  have hb := K.nonneg
  apply inner_estimate (by positivity)
  intro g
  rw [P.paired D]
  have ht := P.energy K L f
  exact (K.upper _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left ht hb)
    (D.energy K.flip J g) (norm_nonneg _) (mul_nonneg hb ((norm_nonneg _).trans ht))).trans_eq
    (by ring))

end NonLocalLib.Application.H7.OneSided
