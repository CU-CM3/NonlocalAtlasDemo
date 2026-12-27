module

public import NonLocalLib.Application.I6GradedShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local estimate including the scaled gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

namespace Shape
variable {K : Chart d h} {σ : Type*} {v : σ → Plane d} (S : Shape K C v)


theorem pair_error (K : Chart d h) (f : Field d) (x : Plane d) :
    ‖((K.u f x,h • K.grad f x) : Pair d) - (K.affine f (K.loc x),h • K.slope f)‖^2 ≤
      ‖K.defect f x‖^2 + h^2*‖K.delta f x‖^2 := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  change (max ‖K.defect f x‖ ‖h • K.grad f x-h • K.slope f‖)^2 ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs h]
  unfold Chart.delta
  rcases le_total ‖K.defect f x‖ (|h| * ‖K.grad f x-K.slope f‖) with hi|hi
  · rw [max_eq_right hi,mul_pow,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left hi]
  exact le_add_of_nonneg_right (by positivity)

def error (a : σ → ℝ) (f : Field d) :=
  K.R.avg (fun x => ‖S.mismatch a f x‖^2)

theorem error_bound (f : Field d) {a : σ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ j ∈ S.nodes, (a j - K.affine f (v j))^2 ≤ T) :
    S.error a f ≤ 2 * (C^4*T + (Region.pc d ^ 2 + Region.pc d)*h^4*K.mass f) := by
  let L := fun x => ‖K.defect f x‖^2
  let G := fun x => ‖K.delta f x‖^2
  have hL : Continuous L := (K.defect_cont f).norm.pow 2
  have hG : Continuous G := (K.delta_cont f).norm.pow 2
  let b := fun j => K.affine f (v j)
  have he (x : Plane d) (hx : x ∈ K.R.cell) :
      ‖S.mismatch a f x‖^2 ≤ 2 * (C^4*T + (L x + h^2*G x)) := by
    let z : Pair d := (K.u f x,h • K.grad f x)
    have hm := norm_sub_le_norm_sub_add_norm_sub (S.assemble a x) (S.assemble b x) z
    rw [norm_sub_rev (S.assemble b x) z] at hm
    have hrep : S.assemble b x = (K.affine f (K.loc x),h • K.slope f) :=
      S.exactAffine (K.constant f) (K.slope f) x hx
    apply (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans
    have hb : ‖z - S.assemble b x‖^2 ≤ L x+h^2*G x := by
      rw [hrep]
      exact pair_error K f x
    have ha := S.shape_bound (a:=a) (b:=b) hT hd hx
    nlinarith only [ha,hb,sq_nonneg (‖S.assemble a x-S.assemble b x‖-‖z-S.assemble b x‖)]
  have hc : Continuous (fun x => L x + h^2 * G x) :=
    hL.add (continuous_const.mul hG)
  apply (K.R.avg_mono (g:=fun x => 2 * (C^4*T + (L x + h^2*G x)))
    ((S.mismatch_cont a f).norm.pow 2)
    (continuous_const.mul (continuous_const.add hc)) he).trans
  rw [K.R.avg_mul,K.R.avg_add (f:=fun _ => C^4*T) continuous_const hc,K.R.avg_const,
    K.R.avg_add hL (g:=fun x => h^2*G x) (continuous_const.mul hG),K.R.avg_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_right
  exact (add_le_add (K.affine_error f) (mul_le_mul_of_nonneg_left (K.gradient_error f)
    (sq_nonneg h))).trans_eq (by ring)

end Shape

end Reference

end NonLocalLib.Application.I6.Graded
