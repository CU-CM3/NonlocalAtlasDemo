module

public import NonLocalLib.Application.I6MatrixShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Angle between the Laplacian and the elliptic operator

The same positive shift is used on each side. The lower bound controls a full graph norm. The upper bound is uniform over the smooth trials.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form.Entries
variable {D : Form T B A} (M : D.Entries) {E : Axes d}
    {f : Field d} (p : E.Test f.u) (hx : E.region T)

variable {v : F} (hb : B.inc v = readField T f.cont) (hg : D.grad v = readField T f.cgrad)
    {y : Lp ℝ 2 (baseVol T)}
    (hy : ‖y + readField T (M.contraction_cont p)‖ ≤ (d:ℝ)^2*M.l*‖D.grad v‖ + A*‖B.inc v‖)

include p hx hy hb hg in
theorem size (ha : 1 ≤ A) :
    ‖y + M.shift • B.inc v‖ ≤ M.upperCost * ‖Axes.imageD M.shift T f‖ := by
  let r := ‖Axes.imageD M.shift T f‖
  have he := M.energy v hb hg
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) M.shift_pos.le) (sq_nonneg ‖D.grad v‖)
  have ht : mass T (traceD f.u) ≤ r := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact le_trans (le_trans (le_add_of_nonneg_right hn)
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg M.shift) (sq_nonneg ‖B.inc v‖)))) he.le
  have hu : M.shift * ‖B.inc v‖ ≤ r := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]
    exact le_trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) hn)) he.le
  have hv : ‖B.inc v‖ ≤ r := (le_mul_of_one_le_left (norm_nonneg _) M.shift_one).trans hu
  have hw : ‖D.grad v‖ ≤ r := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (le_mul_of_one_le_left (sq_nonneg _) (by linarith [M.shift_one] : 1 ≤ 2*M.shift)).trans
      ((le_add_of_nonneg_left (sq_nonneg _)).trans
        ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg M.shift) (sq_nonneg _))).trans he.le))
  let c := readField T (M.contraction_cont p)
  have hc : ‖c‖ ≤ (d:ℝ)^2*M.R₀*r := (M.upper p hx).trans
    (mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg _) M.nn))
  have h₁ := hy.trans (add_le_add
    (mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg _) M.l.coe_nonneg))
    (mul_le_mul_of_nonneg_left hv (zero_le_one.trans ha)))
  have h₂ : ‖y‖ ≤ ‖y+c‖+‖c‖ := by simpa using norm_sub_le (y+c) c
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg M.shift_pos.le,upperCost]
  change ‖y‖ + _ ≤ _ * r
  change ‖y + c‖ ≤ _ at h₁
  linarith only [hc,hu,h₁,h₂]

include p hx hy hb hg in
theorem angle [CompleteSpace F] (ha : 1 ≤ A) (he : B.inc.adjoint y = v) :
    ‖Axes.imageD M.shift T f‖^2 ≤ (4*A) *
      ⟪y + M.shift • B.inc v,Axes.imageD M.shift T f⟫ := by
  let t := readField T (lap_cont f)
  let c := readField T (M.contraction_cont p)
  have hr : mass T (traceD f.u)^2 ≤ A * (⟪c,t⟫ +
      (d:ℝ)^3 * (2*M.l*mass T (traceD f.u)*‖D.grad v‖)) := by
    have hh := M.coercive p hx ha
    have hc : ⟪c,t⟫ = ∫ x, M.contraction f x * traceD f.u x ∂baseVol T := by
      unfold c t
      rw [inner_read,trace_lap]
      simp only [Real.inner_apply,baseVol]
    rw [hc,hg]
    exact hh
  have ht := (le_abs_self _).trans ((abs_real_inner_le_norm (y+c) t).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))
  rw [inner_add_left,show ‖t‖ = mass T (traceD f.u) by rw [trace_lap]; exact mass_read _ _] at ht
  have hi := D.green v f
  rw [← hg,real_inner_self_eq_norm_sq] at hi
  have ho : ⟪y,B.inc v⟫ = ‖v‖^2 := by
    rw [← B.inc.adjoint_inner_left,he,real_inner_self_eq_norm_sq]
  have eq : ⟪y + M.shift • B.inc v,Axes.imageD M.shift T f⟫ =
      -⟪y,t⟫ + M.shift*‖v‖^2 + M.shift*‖D.grad v‖^2 + M.shift^2*‖B.inc v‖^2 := by
    rw [Axes.imageD,← hb,inner_add_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,ho,hi]
    unfold t
    ring
  rw [← M.energy v hb hg,eq]
  apply M.absorb ha
  unfold price
  linarith only [hr,mul_le_mul_of_nonneg_left ht (zero_le_one.trans ha)]

#print axioms size
#print axioms angle

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
