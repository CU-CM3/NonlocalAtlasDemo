module

public import NonLocalLib.Application.S12InterpolationCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Cubic cardinal factors in the paper's normalization

Leng et al. (2020), arXiv:2001.00649v2, Eqs. (24)–(25),
p. 10. The radius is |x−kh|/(2h). On the overlap the
two polynomial expressions agree. At and beyond the
edge of the support the weight is zero.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

def phi (r : ℝ) :=
  if 0 ≤ r ∧ r ≤ 1/2 then 2/3-4*r^2+4*r^3
  else if 1/2 ≤ r ∧ r ≤ 1 then 4/3*(1-r)^3 else 0

def factor (h x : ℝ) (k : ℤ) := phi (|x-(k:ℝ)*h|/(2*h))

variable {h x t : ℝ} {k : ℤ}

theorem inner (ht : t ∈ Icc (0:ℝ) 1) :
    phi (t/2) = (4-6*t^2+3*t^3)/6 := by
  have a : 0 ≤ t/2 ∧ t/2 ≤ 1/2 := by constructor <;> linarith only [ht.1,ht.2]
  rw [phi,ite_eq_left a]
  ring

theorem outer (ht : t ∈ Icc (1:ℝ) 2) :
    phi (t/2) = (2-t)^3/6 := by
  have a : 1/2 ≤ t/2 ∧ t/2 ≤ 1 := by constructor <;> linarith only [ht.1,ht.2]
  unfold phi
  split
  next b =>
    have e : t = 1 := by linarith only [ht.1,b.2]
    norm_num [e]
  ring

theorem factor_eq (hh : 0 < h) (x : ℝ) (k : ℤ) :
    factor h x k = phi (|x/h-k|/2) := by
  unfold factor
  rw [div_sub' hh.ne',abs_div,abs_of_pos hh,mul_comm h (k:ℝ),div_div,mul_comm h 2]

theorem factor_far (hh : 0 < h)
    (far : k < knot h x-1 ∨ knot h x+2 < k) : factor h x k = 0 := by
  have l : (knot h x:ℝ) ≤ x/h := Int.floor_le _
  have u : x/h < (knot h x:ℝ)+1 := Int.lt_floor_add_one _
  have d : 1 ≤ |x/h-k|/2 := by
    rcases far with a|a
    · have z : (k:ℝ)+2 ≤ (knot h x:ℝ) := by exact_mod_cast (show k+2 ≤ knot h x by omega)
      linarith only [l,z,le_abs_self (x/h-k)]
    have z : (knot h x:ℝ)+3 ≤ (k:ℝ) := by exact_mod_cast (show knot h x+3 ≤ k by omega)
    linarith only [u,z,neg_le_abs (x/h-k)]
  rw [factor_eq hh,phi,ite_eq_right (by intro b; linarith only [b.2,d])]
  split
  next b => rw [le_antisymm b.2 d]; norm_num
  rfl

theorem four_factors (hh : 0 < h) (x : ℝ) :
    let t := localCoord h x
    let n := knot h x
    factor h x (n-1) = (1-t)^3/6 ∧
    factor h x n = (4-6*t^2+3*t^3)/6 ∧
    factor h x (n+1) = (4-6*(1-t)^2+3*(1-t)^3)/6 ∧
    factor h x (n+2) = t^3/6 := by
  let t := localCoord h x
  have ht : t ∈ Ico (0:ℝ) 1 := coord_mem _ _
  dsimp only
  simp only [factor_eq hh,Int.cast_sub,Int.cast_one,Int.cast_add,Int.cast_ofNat]
  rw [show x/h-((knot h x:ℝ)-1) = 1+t by unfold t localCoord; ring,
    show x/h-((knot h x:ℝ)+1) = -(1-t) by unfold t localCoord; ring,
    show x/h-((knot h x:ℝ)+2) = -(2-t) by unfold t localCoord; ring]
  change phi (|1+t|/2) = _ ∧ phi (|t|/2) = _ ∧ phi (|-(1-t)|/2) = _ ∧ phi (|-(2-t)|/2) = _
  have l : 1+t ∈ Icc (1:ℝ) 2 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have m : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have r : 2-t ∈ Icc (1:ℝ) 2 := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  rw [abs_of_pos (zero_lt_one.trans_le l.1),abs_of_nonneg ht.1,abs_neg,abs_of_nonneg m.1,
    abs_neg,abs_of_pos (zero_lt_one.trans_le r.1),outer l,inner (Ico_subset_Icc_self ht),
    inner m,outer r]
  unfold t
  exact ⟨by ring,rfl,rfl,by ring⟩

#print axioms four_factors

end NonLocalLib.Application.S12.Interpolation
