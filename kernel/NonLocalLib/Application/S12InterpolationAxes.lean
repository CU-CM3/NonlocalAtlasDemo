module

public import NonLocalLib.Application.S12InterpolationAccuracy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Coordinate restrictions and directional spline operators

An axis is indexed by an arbitrary decidable type. All
derivatives below are ordinary partial derivatives along
coordinate lines. The derivative relation controls the
whole line, not just a single grid cell.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]

abbrev ScalarMap (ι : Type*) := (ι → ℝ) → ℝ

def line (i : ι) (u : ScalarMap ι) (x : ι → ℝ) (t : ℝ) := u (update x i t)

def PD (i : ι) (u : ScalarMap ι) (x : ι → ℝ) := deriv (line i u x) (x i)

def Partial (i : ι) (u v : ScalarMap ι) : Prop := ∀ x, Diff (line i u x) (line i v x)

def liftRow (R : ℝ → (ℝ → ℝ) → ℝ → ℝ) (h : ι → ℝ) (i : ι) (u : ScalarMap ι)
    (x : ι → ℝ) := R (h i) (line i u x) (x i)

def V := @liftRow ι _ interpolate
def G := @liftRow ι _ gradient
def H := @liftRow ι _ second

variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

@[simp] theorem line_self (i : ι) (u : ScalarMap ι) (x : ι → ℝ) : line i u x (x i) = u x :=
  congrArg u (update_eq_self _ _)

theorem Partial.pd (h : Partial i u v) : PD i u = v := by
  funext x
  rw [PD,(h x (x i)).deriv,line_self]

theorem Partial.sub {w z : ScalarMap ι} (a : Partial i u v) (b : Partial i w z) :
    Partial i (u-w) (v-z) :=
  fun x t => (a x t).fun_sub (b x t)

theorem lifted_line (R : ℝ → (ℝ → ℝ) → ℝ → ℝ) (h : ι → ℝ) (i : ι) (u : ScalarMap ι)
    (x : ι → ℝ) : line i (liftRow R h i u) x = R (h i) (line i u x) := by
  funext t
  have e : line i u (update x i t) = line i u x := by funext z; simp [line]
  simp [line,liftRow,e]

theorem self_V (h : ι → ℝ) (i : ι) (u : ScalarMap ι) :
    Partial i (V h i u) (G h i u) := by
  intro x
  rw [V,G,lifted_line,lifted_line]
  exact spline_deriv _ _

theorem self_G (h : ι → ℝ) (i : ι) (u : ScalarMap ι) :
    Partial i (G h i u) (H h i u) := by
  intro x
  rw [G,H,lifted_line,lifted_line]
  exact gradient_deriv _ _

theorem partial_data (ne : j ≠ i) (a : Partial j u v) (h x : ι → ℝ) (k : ℝ) :
    Diff (fun t => data (h i) (x i) (line i u (update x j t)) k)
      (fun t => data (h i) (x i) (line i v (update x j t)) k) := by
  simpa only [data,line,update_comm ne] using!
    a (update x i (atNode (h i) (x i) k))

end NonLocalLib.Application.S12.Interpolation
