module

public import NonLocalLib.Application.P2Paired
public import NonLocalLib.Kernel.UpperTwist
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — positive-volume sets of affected and unchanged bonds

An explicit continuous twist and a one-sided stretch agree with the
reference below the horizontal plane. The twist preserves all lengths
from the origin. At a lower off-axis point its opposite bond turns, so
the paired force becomes nonzero on an open set.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

open UpperTwist

variable {δ : ℝ}

def below (δ : ℝ) :=
  ball (0:Vec3) δ ∩ {x | x 2 < 0} ∩ {x | paired twist x ≠ 0}

def above (δ : ℝ) := ball (0:Vec3) δ ∩ {x | 0 < x 2}

def witness (r : ℝ) := xyz r 0 (-r)

theorem witness_mem (hd : 0 < δ) : witness (δ/4) ∈ ball (0:Vec3) δ := by
  rw [mem_ball,dist_zero_right]
  have h : ‖witness (δ/4)‖^2 < δ^2 := by
    rw [sq_three,witness,coord0,coord1,coord2]
    nlinarith [sq_pos_of_pos hd]
  exact lt_of_not_ge fun hn => h.not_ge (pow_le_pow_left₀ hd.le hn 2)

theorem witness_turn {r : ℝ} (hr : 0 < r) : paired twist (witness r) ≠ 0 := by
  have hx : witness r 2 ≤ 0 := neg_nonpos.mpr hr.le
  intro he
  rw [paired,twist_fixed hx] at he
  have hz := congrArg (fun v : Vec3 => v 1) he
  have hq : 0 < s r := by unfold s; positivity
  simp only [PiLp.add_apply,witness,coord0,coord1,coord2,twist,turn,PiLp.neg_apply,
    neg_neg,max_eq_right hr.le,neg_zero,mul_zero,zero_add,add_zero,PiLp.zero_apply] at hz
  exact (mul_ne_zero hq.ne' (neg_ne_zero.mpr hr.ne')) hz

theorem below_pos (hd : 0 < δ) : IsOpen (below δ) ∧ 0 < volume (below δ) := by
  have h : IsOpen (below δ) := by
    have hp : Continuous (paired twist) := twist_continuous.add (twist_continuous.comp continuous_neg)
    exact (isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)).inter
      (isOpen_ne_fun hp continuous_const)
  have h₀ : 0 < δ/4 := by positivity
  exact ⟨h,h.measure_pos volume ⟨witness (δ/4),⟨witness_mem hd,neg_lt_zero.mpr h₀⟩,
    witness_turn h₀⟩⟩

theorem above_pos (hd : 0 < δ) : 0 < volume (above δ) := by
  have h : IsOpen (above δ) := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  apply h.measure_pos volume
  refine ⟨-witness (δ/4),?_,?_⟩
  · simpa only [mem_ball,dist_zero_right,norm_neg] using witness_mem hd
  change 0 < -witness (δ/4) 2
  simp [witness,hd]

theorem angle_change {x : Vec3} (hx : x ∈ below δ) :
    ⟪x,-x⟫ < ⟪twist x,twist (-x)⟫ := by
  have h := sq_pos_of_pos (norm_pos_iff.mpr hx.2)
  rw [paired,norm_add_sq_real,twist_norm,twist_norm,norm_neg] at h
  rw [inner_neg_right,real_inner_self_eq_norm_sq]
  linarith only [h]

#print axioms below_pos
#print axioms above_pos
#print axioms angle_change

end NonLocalLib.Application.P2.Constitutive
