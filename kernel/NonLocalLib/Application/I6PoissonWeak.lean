module
public import NonLocalLib.Application.I6BasePoincare
public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Unconditional weak solvability of the comparison problem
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
namespace Form

open NonLocalLib.Kernel.Variational
variable (D : Form T B A)

def laplaceForm : F →L[ℝ] F →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp D.grad D.grad

theorem laplace_coercive [NeZero d] (ha : 1 ≤ A) : IsCoercive D.laplaceForm := by
  obtain ⟨r,_,hr⟩ := D.has_width
  have ha₀ : 0 < A := zero_lt_one.trans_le ha
  have hp : 0 < A * (1+r^2) := by positivity
  refine ⟨1 / (A * (1+r^2)),by positivity,fun v => ?_⟩
  change 1 / (A * (1+r^2)) * ‖v‖ * ‖v‖ ≤ ⟪D.grad v,D.grad v⟫
  rw [mul_assoc,div_mul_eq_mul_div,one_mul,div_le_iff₀ hp,real_inner_self_eq_norm_sq,← sq]
  apply (D.energy_cost ha v).trans
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (pow_le_pow_left₀ (norm_nonneg _) (hr v) 2)) ha₀.le).trans_eq ?_
  ring

theorem weak_poisson [NeZero d] [CompleteSpace F] (ha : 1 ≤ A) (f : Lp ℝ 2 (baseVol T)) :
    ∃! v, D.poisson f v := by
  let L := (innerSL ℝ f).comp B.inc
  have hc := D.laplace_coercive ha
  exact ⟨solve _ hc L, fun w => (solve_apply _ hc L w).symm,
    fun v hv => eq_solve _ hc L (fun w => (hv w).symm)⟩

#print axioms laplace_coercive
#print axioms weak_poisson

end Form

end NonLocalLib.Application.I6.Graded.Fifth
