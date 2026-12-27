module

public import NonLocalLib.Application.H7SideResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary and coordinate-weighted approximation on the trial space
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

def near (V : Submodule ℝ X) (z : X) (r : ℝ) := ∃ v ∈ V, ‖z-v‖ ≤ r

structure Accuracy (P : Response a i V) (m : X →ₗ[ℝ] X) (R W : ℝ) : Prop where
  ordinary : ∀ f, near V (P.u f) (R * ‖f‖)
  weighted : ∀ f, near V (m (P.u f)) (W * ‖f‖)
  product : ∀ y ∈ V, near V (m y) (W * ‖y‖)

namespace Response
variable (P : Response a i V)

theorem stability (K : Bounds a i B) (f : H) : ‖P.uh f‖ ≤ B^2 * ‖f‖ := by
  have hb := K.nonneg
  rcases (norm_nonneg (P.uh f)).eq_or_lt with h|h
  · rw [← h]
    positivity
  apply (mul_le_mul_iff_left₀ h).mp
  rw [← sq]
  refine (K.lower _).trans ?_
  rw [P.test f _ (P.member _)]
  refine (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (K.incl _) (norm_nonneg _))) hb).trans_eq ?_
  ring

theorem energy (K : Bounds a i B) (G : Accuracy P m R W) (f : H) :
    ‖P.err f‖ ≤ B^2 * R * ‖f‖ := by
  obtain ⟨y,hy,he⟩ := G.ordinary f
  have hb := K.nonneg
  have hx : a (P.err f) (P.err f) = a (P.err f) (P.u f-y) := by
    change a (P.err f) (P.u f-P.uh f) = _
    rw [map_sub,map_sub]
    rw [P.orthogonal f (P.member f),P.orthogonal f hy]
  rcases (norm_nonneg (P.err f)).eq_or_lt with h|h
  · rw [← h,mul_assoc]
    exact mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans he)
  apply (mul_le_mul_iff_right₀ h).mp
  rw [← sq]
  refine (K.lower _).trans ?_
  rw [hx]
  refine (mul_le_mul_of_nonneg_left (((le_abs_self _).trans (K.upper _ _)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) hb).trans_eq ?_
  ring

theorem weighted (K : Bounds a i B) (G : Accuracy P m R W) (hw : 0 ≤ W) (f : H) :
    near V (m (P.err f)) ((1+B^2)*W*‖f‖) := by
  obtain ⟨y,hy,ey⟩ := G.weighted f
  obtain ⟨z,hz,ez⟩ := G.product _ (P.member f)
  refine ⟨y-z,V.sub_mem hy hz,?_⟩
  rw [err,map_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add ey
    (ez.trans (mul_le_mul_of_nonneg_left (P.stability K f) hw))).trans_eq (by ring))

end Response

end NonLocalLib.Application.H7.OneSided
