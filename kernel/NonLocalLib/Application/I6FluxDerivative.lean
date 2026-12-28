module

public import NonLocalLib.Application.I6MatrixUpper
public import NonLocalLib.Application.I6PhysicalFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Entrywise differentiation of the flux

Use compactly supported tests in the form domain. The error incurred by differentiating a Lipschitz entry is bounded by its Lipschitz constant times the L² norm of the corresponding first derivative.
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
local notation "dx" => NonLocalLib.Kernel.BoxFlux.deriv
namespace Form.Entries
variable {D : Form T B A} (M : D.Entries) {E : Axes d}
    {f : Field d} (p : E.Test f.u) (hx : E.region T)

variable {v : F} (hv : D.grad v = readField T f.cgrad) {w : Field d}
    (hw : tsupport w.u ⊆ interior (body T))

include p hx hw in
theorem entry_derivative (j k : Fin d) :
    |∫ x, M.a j k x * (dx j (dx k f.u) x * w.u x + dx k f.u x * dx j w.u x) ∂baseVol T| ≤
      M.l*‖readField T f.cgrad‖*‖readField T w.cont‖ := by
  have hz : E.faceZero j (fun x => dx k f.u x * w.u x) := by
    intro x he
    apply mul_eq_zero_of_right
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have ha := E.strict hx (hw h) j
    exact he.elim ha.1.ne' ha.2.ne
  have hk : ContDiff ℝ 1 (dx k f.u) := (BoxFlux.smooth p.regular k).of_le (by simp)
  have hh := E.coefficient hx (hk.mul (field_c1 w)) hz (M.lip j k)
  simp_rw [BoxFlux.mul hk (field_c1 w)] at hh
  rw [mul_assoc,mass_read T w.cont]
  exact hh.trans (mul_le_mul_of_nonneg_left ((mixed_bound T hk.continuous w.cont).trans
    (mul_le_mul_of_nonneg_right (slope_mass T f k) (mass_nn T _))) M.l.coe_nonneg)

include p hx hw hv in
theorem compact_defect :
    |⟪readField T (M.contraction_cont p),readField T w.cont⟫ +
      ⟪D.act v,readField T w.cgrad⟫| ≤
      (d:ℝ)^2 * (M.l*‖D.grad v‖*‖readField T w.cont‖) := by
  let g (j k : Fin d) (x : Plane d) :=
    M.a j k x * (dx j (dx k f.u) x * w.u x + dx k f.u x * dx j w.u x)
  have hg (j k) : Continuous (g j k) :=
    (M.lip j k).continuous.mul (((p.second j k).mul w.cont).add
      ((BoxFlux.smooth p.regular k).continuous.mul (continuous_deriv (field_c1 w) j)))
  have he : ⟪readField T (M.contraction_cont p),readField T w.cont⟫ +
       ⟪D.act v,readField T w.cgrad⟫ = ∫ x, ∑ j, ∑ k, g j k x ∂baseVol T := by
    rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [D.act_ae v,read_ae T (M.contraction_cont p),read_ae T f.cgrad,
      read_ae T w.cont,read_ae T w.cgrad,ae_restrict_mem (compact_body T).measurableSet]
      with x hd he hf hw hw' hy
    rw [hd,he,hv,hf,hw,hw',M.matchOn x hy,Real.inner_apply,contraction,Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold g
    rw [dx_field f k x,dx_field w j x]
    ring
  rw [he,double_base hg T,hv]
  exact double_bound (M.entry_derivative p hx hw)

#print axioms compact_defect

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
