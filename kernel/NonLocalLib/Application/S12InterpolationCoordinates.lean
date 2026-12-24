module

public import NonLocalLib.Application.S12InterpolationKnots
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Physical coordinates of the four-point cardinal rule

Here h may be any positive directional step. The derivative
identities hold even when the evaluation point is a knot.
Only four neighboring samples are needed along the line.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

def knot (h x : ℝ) := ⌊x/h⌋

def localCoord (h x : ℝ) := x/h - knot h x

def atNode (h x j : ℝ) := ((knot h x : ℝ) + j)*h

def data (h x : ℝ) (f : ℝ → ℝ) (j : ℝ) := f (atNode h x j)

def interpolate (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := value (localCoord h x) (data h x f)

def gradient (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := slope (localCoord h x) (data h x f) / h

def second (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  curvature (localCoord h x) (data h x f) / h^2

theorem coord_mem (h x : ℝ) : localCoord h x ∈ Ico (0:ℝ) 1 := by
  unfold localCoord knot
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith only [Int.lt_floor_add_one (x/h)]⟩

theorem spline_deriv (h : ℝ) (f : ℝ → ℝ) : Diff (interpolate h f) (gradient h f) := by
  have e := patch_diff (match_value h f) (match_slope h f)
    (fun n t => (derivatives t (nodes h f n)).1)
  intro x
  change HasDerivAt (fun s => patch (row value h f) (s/h)) (patch (row slope h f) (x/h)/h) x
  simpa only [comp_def,mul_one_div] using!
    (e (x/h)).comp x ((hasDerivAt_id' x).div_const h)

theorem gradient_deriv (h : ℝ) (f : ℝ → ℝ) : Diff (gradient h f) (second h f) := by
  have e := patch_diff (match_slope h f) (match_curvature h f)
    (fun n t => (derivatives t (nodes h f n)).2)
  intro x
  change HasDerivAt (fun s => patch (row slope h f) (s/h)/h)
    (patch (row curvature h f) (x/h)/h^2) x
  simpa only [comp_def,mul_one_div,div_div,sq] using!
    (((e (x/h)).comp x ((hasDerivAt_id' x).div_const h)).div_const h)

variable {h x j M : ℝ} {f : ℝ → ℝ}

theorem atNode_eq (hh : 0 < h) (x j : ℝ) :
    atNode h x j - x = h*(j-localCoord h x) := by
  unfold atNode localCoord
  field_simp
  ring

theorem node_dist (hh : 0 < h) (hj : j ∈ Icc (-1:ℝ) 2) :
    |atNode h x j-x| ≤ 2*h := by
  have t := coord_mem h x
  have l : |j-localCoord h x| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hj.1,hj.2,t.1,t.2]
  rw [atNode_eq hh,abs_mul,abs_of_pos hh,mul_comm 2]
  exact mul_le_mul_of_nonneg_left l hh.le

theorem four {g : ℝ → ℝ} (b : ∀ j ∈ Icc (-1:ℝ) 2, |g j| ≤ M) : Bound g M :=
  ⟨b _ (by norm_num),b _ (by norm_num),b _ (by norm_num),b _ (by norm_num)⟩

theorem stable (h : ℝ) (b : ∀ y, |f y| ≤ M) (x : ℝ) : |interpolate h f x| ≤ M :=
  value_bound (coord_mem h x).1 (coord_mem h x).2.le (four (fun _ _ => b _))

#print axioms spline_deriv
#print axioms gradient_deriv

end NonLocalLib.Application.S12.Interpolation
