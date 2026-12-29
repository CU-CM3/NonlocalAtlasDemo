module
public import NonLocalLib.Application.I6HighModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Coordinate estimates on the closed graph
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

theorem entry_norm (T : Board d h C N ι σ) (q : MatrixSpace T) (i j : Fin d) :
    ‖rowEntry T (frame d i) (frame d j) q‖ ≤ ‖q‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [row_ae T (frame d i) (frame d j) q] with x hx
  rw [hx,Real.norm_eq_abs,real_inner_comm]
  exact entry_bound _ _ _

theorem directional_norm (T : Board d h C N ι σ) (z : Lp (Plane d) 2 (baseVol T)) (i j : Fin d) :
    ‖directionalFlux T (frame d i) (frame d j) z‖ ≤ ‖z‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [directional_ae T (frame d i) (frame d j) z] with x hx
  rw [hx,norm_smul,Real.norm_eq_abs,(frame d).norm_eq_one,mul_one]
  apply (abs_real_inner_le_norm _ _).trans
  rw [(frame d).norm_eq_one,one_mul]

theorem directional_sum (T : Board d h C N ι σ) (z : Lp (Plane d) 2 (baseVol T)) :
    (∑ i, directionalFlux T (frame d i) (frame d i) z) = z := by
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i => directional_ae T (frame d i) (frame d i) z),
    Lp.coeFn_finsetSum (Finset.univ : Finset (Fin d))
      (fun i => directionalFlux T (frame d i) (frame d i) z)] with x hx he
  rw [he]
  simp only [Finset.sum_apply,hx,comp_frame]
  exact rebuild _

theorem diagonal_sum (T : Board d h C N ι σ) (z w : Lp (Plane d) 2 (baseVol T)) (c : ℝ) :
    (∑ i, ∑ j, ⟪(if i = j then c else 0) •
      directionalFlux T (frame d i) (frame d j) z,w⟫) = c * ⟪z,w⟫ := by
  simp only [real_inner_smul_left,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.mul_sum,← sum_inner,directional_sum]

#print axioms entry_norm
#print axioms directional_norm
#print axioms directional_sum
#print axioms diagonal_sum

end NonLocalLib.Application.I6.Graded.Fifth
