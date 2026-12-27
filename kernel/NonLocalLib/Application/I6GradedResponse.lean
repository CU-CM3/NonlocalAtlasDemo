module

public import NonLocalLib.Application.I6GradedLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identification of the truncated response from the energy norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : Base H F}

namespace Slab
variable (D : Slab B E s Y)


include D in
theorem trial_trace_limit (i : ℕ) (hg : 3 ≤ γ*(2*s)) :
    Tendsto (fun M : ℕ => trial s (B.e i) Y γ M 0) atTop (𝓝 (value s (B.e i) Y 0)) := by
  have hγ := zero_lt_one.trans (grade_lower D.order hg)
  have h : Tendsto (fun M : ℕ => value s (B.e i) Y 0 - trial s (B.e i) Y γ M 0)
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (inv_limit (constant s / (2*s)) Y s)
    · filter_upwards [eventually_gt_atTop 0] with M hM
      have hk := level_range D.height hγ hM (show 1 ≤ M from hM)
      exact sub_nonneg.mpr ((value_anti D.order (B.e_pos i) D.height.le)
        (left_mem_Icc.mpr D.height.le) hk hk.1)
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact bottom_gap D.order (B.e_pos i) D.height hg hM
  simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x:=value s (B.e i) Y 0)).sub h

variable [CompleteSpace H] [CompleteSpace E]

theorem response (i : ℕ) :
    D.J (D.J.adjoint (B.basis i)) = value s (B.e i) Y 0 • B.basis i := by
  let g := 3/(2*s)
  have h₀ : 0 < 2*s := by linarith [D.order.1]
  have hg : 3 ≤ g*(2*s) := by rw [show g=3/(2*s) from rfl,div_mul_cancel₀ _ h₀.ne']
  have hγ := zero_lt_one.trans (grade_lower D.order hg)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((D.J.continuous.tendsto _).comp (D.probe_limit i hg))
    ((D.trial_trace_limit i hg).smul (tendsto_const_nhds (x:=B.basis i)))
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact D.probe_trace i hγ hM

theorem coefficient (i : ℕ) (f : H) :
    ⟪B.basis i,D.J (D.J.adjoint f)⟫ = value s (B.e i) Y 0 * ⟪B.basis i,f⟫ := by
  rw [← D.J.adjoint_inner_left,D.J.adjoint_inner_right,D.response,real_inner_smul_left]

theorem load_norm (S : Finset ℕ) (d : ℕ → ℝ) :
    ‖D.J.adjoint (B.load S d)‖^2 = ∑ i ∈ S, (d i)^2 * value s (B.e i) Y 0 := by
  rw [← real_inner_self_eq_norm_sq,D.J.adjoint_inner_left,real_inner_comm,B.load_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [D.coefficient,B.coeff_load,ite_eq_left hi]
  ring

#print axioms response

end Slab

end NonLocalLib.Application.I6.Graded
