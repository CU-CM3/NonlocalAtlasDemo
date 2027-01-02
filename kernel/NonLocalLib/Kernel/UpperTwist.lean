module

public import NonLocalLib.Kernel.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Two injective deformations which agree below a plane

One stretches positive heights. The other rotates each horizontal
slice through a height-dependent angle, preserving every length from
the origin. The rational parametrization gives an explicit inverse.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.UpperTwist

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open EdgeKernel

def xyz (a b c : ℝ) : Vec3 := WithLp.toLp 2 ![a,b,c]

@[simp] theorem coord0 (a b c : ℝ) : xyz a b c 0 = a := rfl
@[simp] theorem coord1 (a b c : ℝ) : xyz a b c 1 = b := rfl
@[simp] theorem coord2 (a b c : ℝ) : xyz a b c 2 = c := rfl

@[simp] theorem xyz_self (x : Vec3) : xyz (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

theorem xyz_continuous {a b c : Vec3 → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : Continuous fun x => xyz (a x) (b x) (c x) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (f:=fun x => ![a x,b x,c x]) (continuous_pi fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb
  exact hc

theorem sq_three (x : Vec3) : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,add_assoc]

def stretch (x : Vec3) := xyz (x 0) (x 1) (x 2 + max 0 (x 2))

theorem stretch_continuous : Continuous stretch :=
  xyz_continuous (by fun_prop) (by fun_prop) (by fun_prop)

theorem stretch_fixed {x : Vec3} (h : x 2 ≤ 0) : stretch x = x := by
  simp [stretch,max_eq_left h]

theorem stretch_inj : Function.Injective stretch := by
  intro x y h
  have he (i : Fin 3) := congrArg (fun z : Vec3 => z i) h
  have hz : x 2 + max 0 (x 2) = y 2 + max 0 (y 2) := he 2
  ext i
  fin_cases i
  · exact he 0
  · exact he 1
  change x 2 = y 2
  rcases lt_trichotomy (x 2) (y 2) with hx|hx|hx
  · linarith [max_le_max le_rfl hx.le (a:=(0:ℝ))]
  · exact hx
  linarith [max_le_max le_rfl hx.le (a:=(0:ℝ))]

theorem stretch_growth {x : Vec3} (h : 0 < x 2) : ‖x‖ < ‖stretch x‖ := by
  have he : ‖x‖^2 < ‖stretch x‖^2 := by
    rw [sq_three,sq_three,stretch,coord0,coord1,coord2,max_eq_right h.le]
    nlinarith [sq_pos_of_pos h]
  exact lt_of_not_ge (fun hn => he.not_ge (pow_le_pow_left₀ (norm_nonneg _) hn 2))

def c (t : ℝ) := (1-t^2)/(1+t^2)
def s (t : ℝ) := (2*t)/(1+t^2)

theorem circle (t : ℝ) : c t ^ 2 + s t ^ 2 = 1 := by
  unfold c s
  field_simp
  ring

def turn (t : ℝ) (x : Vec3) :=
  xyz (c t*x 0 - s t*x 1) (s t*x 0 + c t*x 1) (x 2)

theorem turn_norm (t : ℝ) (x : Vec3) : ‖turn t x‖ = ‖x‖ := by
  have he : ‖turn t x‖^2 = ‖x‖^2 := by
    rw [sq_three,sq_three,turn,coord0,coord1,coord2]
    linear_combination ((x 0)^2+(x 1)^2) * circle t
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem turn_twice (t : ℝ) (x : Vec3) : turn (-t) (turn t x) = x := by
  have hc : c (-t) = c t := by simp [c]
  have hs : s (-t) = -s t := by simp [s,neg_div]
  unfold turn
  simp only [coord0,coord1,coord2,hc,hs]
  conv_rhs => rw [← xyz_self x]
  congr 1
  · linear_combination x 0 * circle t
  · linear_combination x 1 * circle t

def twist (x : Vec3) := turn (max 0 (x 2)) x

theorem twist_fixed {x : Vec3} (h : x 2 ≤ 0) : twist x = x := by
  simp [twist,max_eq_left h,turn,c,s]

theorem twist_inj : Function.Injective twist := by
  have hi : Function.LeftInverse (fun y : Vec3 => turn (-(max 0 (y 2))) y) twist :=
    fun x => turn_twice _ x
  exact hi.injective

theorem twist_continuous : Continuous twist := by
  unfold twist turn c s
  apply xyz_continuous <;> fun_prop (disch:=intro x; positivity)

theorem twist_norm (x : Vec3) : ‖twist x‖ = ‖x‖ := turn_norm _ _

#print axioms twist_norm
#print axioms twist_inj
#print axioms stretch_inj

end NonLocalLib.Kernel.UpperTwist
