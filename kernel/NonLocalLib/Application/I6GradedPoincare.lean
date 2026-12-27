module

public import NonLocalLib.Application.I6GradedPairAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean approximation by chord integration in any dimension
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

namespace Region
variable (R : Region d)


def pc (d : ℕ) := 4 * (2:ℝ)^d

theorem pc_pos (d : ℕ) : 0 < pc d := by unfold pc; positivity

theorem variance {f : Plane d → Z} {g : Plane d → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ x, 0 ≤ g x) (hd : R.Along h f g) :
    R.avg (fun x => ‖f x - R.avg f‖^2) ≤ pc d * h^2 * R.avg g := by
  have dev (x : Plane d) : ‖f x - R.avg f‖^2 ≤ R.avg (fun z => ‖f x-f z‖^2) := by
    have h := R.avg_sq (f:=fun z => f x-f z) (continuous_const.sub hf)
    rwa [R.avg_sub (f:=fun _ => f x) continuous_const hf,R.avg_const] at h
  have hi := R.product (q:=fun x z => ‖f x - f z‖^2) (by unfold Function.uncurry; fun_prop)
  have hj := hi.integral_prod_left.const_mul (volume.real R.cell)⁻¹
  have hx := R.integrable (f:=fun x => ‖f x - R.avg f‖^2) ((hf.sub continuous_const).norm.pow 2)
  have le := integral_mono hx hj (fun x => dev x)
  simp only [integral_const_mul,Function.uncurry_apply_pair] at le
  unfold avg
  simp only [smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left le (inv_nonneg.mpr R.pos.le)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (R.pair_bound hf hg hp hd) (inv_nonneg.mpr R.pos.le))
    (inv_nonneg.mpr R.pos.le)).trans_eq
  unfold pc
  have := R.pos
  field_simp

#print axioms variance

end Region

end Reference

end NonLocalLib.Application.I6.Graded
