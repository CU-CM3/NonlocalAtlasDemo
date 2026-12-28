module

public import NonLocalLib.Application.I6FifthGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarization of the energy comparison for variable coefficients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form.Gap
variable {D : Form T B A} (G : Gap D)

theorem quadratic (v : F) :
    ‖v‖^2 = A*‖D.grad v‖^2 - pairing G.c (D.grad v) (D.grad v) + ⟪D.pot (B.inc v),B.inc v⟫ := by
  have hi := (l2_sq (D.grad v)).const_mul A
  have hj := product_int (D.grad v) (D.grad v) G.lip.continuous G.cap
  have hs : Integrable (fun x => A * ‖D.grad v x‖^2 -
      G.c x * ⟪D.grad v x,D.grad v x⟫) (baseVol T) := hi.sub hj
  rw [D.energy,norm_sq_int,pairing,L2.inner_def,← integral_const_mul,← integral_sub hi hj,
    ← integral_add hs (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [G.diagonal,D.pot_ae (B.inc v)] with x hx hy
  rw [hx,real_inner_self_eq_norm_sq,hy,Real.inner_apply]
  ring

theorem compare (v w : F) :
    A*⟪D.grad v,D.grad w⟫ - ⟪v,w⟫ =
      pairing G.c (D.grad v) (D.grad w) - ⟪D.pot (B.inc v),B.inc w⟫ := by
  have he := G.quadratic (v+w)
  rw [map_add,map_add,D.pot_add,inner_add_left,inner_add_right,inner_add_right,
    D.pot_symm (B.inc w) (B.inc v),pairing_expand _ _ G.lip.continuous G.cap,
    norm_add_sq_real,norm_add_sq_real] at he
  linarith only [he,G.quadratic v,G.quadratic w]

theorem potential (D : Form T B A) (v : F) (ha : 1 ≤ A) :
    ‖D.pot (B.inc v)‖ ≤ A * ‖B.inc v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans ha) (norm_nonneg _))
  rw [mul_pow,norm_sq_int,norm_sq_int,← integral_const_mul]
  apply integral_mono_ae (l2_sq _) ((l2_sq _).const_mul _)
  filter_upwards [D.pot_ae (B.inc v),D.nonnegative] with x hx hh
  rw [hx,norm_mul,mul_pow,Real.norm_of_nonneg hh.1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.1 hh.2 _) (sq_nonneg _)

#print axioms compare
#print axioms potential

end Form.Gap

end NonLocalLib.Application.I6.Graded.Fifth
