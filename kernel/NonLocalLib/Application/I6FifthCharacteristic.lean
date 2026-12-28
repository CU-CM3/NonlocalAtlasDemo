module

public import NonLocalLib.Application.I6GradedTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 at order one half, the exact truncated trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
variable {m k Y : ℝ}

theorem half_range : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num

theorem half_constant : constant (1/2) = 1 := by
  have h := constant_pair half_range
  rw [show 1-(1/2:ℝ)=1/2 by norm_num] at h
  nlinarith [constant_pos half_range]

/-- The two choices of sign of the characteristic root give two
conserved quantities for the value and the conormal current. -/
theorem characteristic (hm : 0 < m) (hk : k^2 = m) (hy : 0 < Y) :
    Real.exp (k*Y) * current (1/2) m Y Y = 1 + k*value (1/2) m Y 0 := by
  let v := value (1/2) m Y
  let w := current (1/2) m Y
  let f (y : ℝ) := Real.exp (k*y) * (w y + k*v y)
  have hc : ContinuousOn f (Icc 0 Y) :=
    (continuous_const.mul continuous_id).rexp.continuousOn.mul
      ((current_cont half_range hm hy.le).add
        (continuousOn_const.mul (value_cont half_range hm hy.le)))
  have hd (x : ℝ) (hx : x ∈ Ioo 0 Y) : HasDerivAt f 0 x := by
    have hv : HasDerivAt v (-w x) x := by
      simpa [v,w] using (value_slope (Y:=Y) half_range hm hx.1)
    have hw : HasDerivAt w (-(m*v x)) x := by
      simpa [v,w] using (current_slope (Y:=Y) half_range hm hx.1)
    unfold f
    convert ((hasDerivAt_id' x).const_mul k).exp.mul (hw.add (hv.const_mul k)) using 1
    rw [← hk,Pi.add_apply]
    ring
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f hy hc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
  rw [(hd x hx).deriv,sub_zero,eq_div_iff hy.ne',zero_mul,eq_comm,sub_eq_zero] at he
  simpa only [f,w,v,value_top,current_bottom half_range hm hy.le,half_constant,
    mul_zero,add_zero,Real.exp_zero,one_mul] using he

theorem half_gap_formula (hm : 0 < m) (hk : k^2 = m) (hy : 0 < Y) :
    1 - k*value (1/2) m Y 0 = 2 / (Real.exp (2*k*Y)+1) := by
  have hp := characteristic hm hk hy
  have hn := characteristic hm (k := -k) (by rwa [neg_sq]) hy
  rw [neg_mul,neg_mul,← sub_eq_add_neg] at hn
  have h : Real.exp (2*k*Y) * (1 - k*value (1/2) m Y 0) =
      1 + k*value (1/2) m Y 0 := by
    rw [← hn,← mul_assoc,← Real.exp_add,show 2*k*Y+-(k*Y)= k*Y by ring]
    exact hp
  rw [eq_div_iff (by positivity : Real.exp (2*k*Y)+1 ≠ 0)]
  linarith

#print axioms half_gap_formula

end NonLocalLib.Application.I6.Graded.Fifth
