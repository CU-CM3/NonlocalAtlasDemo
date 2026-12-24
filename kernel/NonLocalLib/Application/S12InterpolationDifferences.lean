module

public import NonLocalLib.Application.S12InterpolationDerivatives
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Finite displacement identities for the composition error

The divergence and outer gradient are taken along two
independent bond vectors. Their difference estimates use
translations and actual ordered derivatives of the spline
error. These identities require no differentiation of a
singular integral.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

def inc (s : ι → ℝ) (u : ScalarMap ι) (x : ι → ℝ) := u (x+s)-u x

omit [Fintype ι] in
theorem Partial.shift (d : Partial i u v) (s : ι → ℝ) :
    Partial i (inc s u) (inc s v) := by
  intro x t
  have e (r : ℝ) : update x i r + s = update (x+s) i (r+s i) := by
    funext j
    by_cases z : j = i
    · subst j; simp
    simp [z]
  have der := (d (x+s) (t+s i)).comp t ((hasDerivAt_id' t).add_const (s i))
  unfold line
  simpa only [inc,e,comp_def,line,mul_one] using! der.fun_sub (d x t)

omit [Fintype ι] in
theorem Regular.shift (d : Regular u) (s : ι → ℝ) : Regular (inc s u) := by
  have a (i : ι) := (d.one i).shift s
  have b (i j : ι) := (d.two i j).shift s
  have c (i j k : ι) := (d.three i j k).shift s
  constructor
  · intro i
    rw [(a i).pd]
    exact a i
  · intro i j
    rw [(a i).pd,(b i j).pd]
    exact b i j
  · intro i j k
    rw [(a i).pd,(b i j).pd,(c i j k).pd]
    exact c i j k
  intro i j k l
  have e := (d.four i j k l).shift s
  rw [(a i).pd,(b i j).pd,(c i j k).pd,e.pd]
  exact e

omit [DecidableEq ι] in
theorem Lip.shift (d : Lip u M) (s : ι → ℝ) : BoundedBy (inc s u) (M*‖s‖) := by
  intro x
  exact (d x (x+s)).trans_eq (by rw [add_sub_cancel_left])

theorem HessBound.shift (d : HessBound u B) (hb : 0 ≤ B) (s : ι → ℝ) :
    AxisBound (inc s u) (dim ι*B*‖s‖) := by
  intro i
  have e := (d i).1.shift s
  rw [e.pd]
  exact ⟨e,((d i).2.lip hb).shift s⟩

theorem HessBound.cross (d : HessBound u B) (hb : 0 ≤ B) (s : ι → ℝ) :
    Lip (inc s u) (dim ι^2*B*‖s‖) := by
  have a := (d.shift hb s).lip (mul_nonneg
    (mul_nonneg (dim_nonneg ι) hb) (norm_nonneg _))
  rwa [show dim ι^2*B*‖s‖ = dim ι*(dim ι*B*‖s‖) by ring]

theorem HessBound.central (d : HessBound u B) (hb : 0 ≤ B) (s x : ι → ℝ) :
    |u (x+s)+u (x-s)-2*u x| ≤ dim ι^2*B*‖s‖^2 := by
  have a := d.cross hb s (x-s) x
  simp only [inc,sub_add_cancel,sub_sub_cancel] at a
  convert a using 1
  · apply congrArg abs;ring
  · ring

theorem third_inc (d : Regular u) (b : Order4 u B) (hb : 0 ≤ B) (s : ι → ℝ) :
    Order3 (inc s u) (dim ι*B*‖s‖) := by
  intro i j k
  rw [((d.one i).shift s).pd,((d.two i j).shift s).pd,((d.three i j k).shift s).pd]
  have a : AxisBound (PD k (PD j (PD i u))) B := fun l => ⟨d.four i j k l,b i j k l⟩
  exact (a.lip hb).shift s

#print axioms HessBound.central
#print axioms third_inc

end NonLocalLib.Application.S12.Interpolation
