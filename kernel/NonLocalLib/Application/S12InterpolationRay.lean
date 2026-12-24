module

public import NonLocalLib.Application.S12InterpolationBounded
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Taylor coefficients along an arbitrary physical bond

A directional coefficient is a contraction of the ordered
partial derivatives with the displacement itself. This
normalization uses no division by the bond length, including
when the displacement is zero.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

def ray (x s : ι → ℝ) (u : ScalarMap ι) (t : ℝ) := u (x+t • s)

def D1 (s : ι → ℝ) (u : ScalarMap ι) (x : ι → ℝ) :=
  ∑ i, s i * PD i u x

def D2 (s : ι → ℝ) (u : ScalarMap ι) (x : ι → ℝ) :=
  ∑ i, s i * D1 s (PD i u) x

def D3 (s : ι → ℝ) (u : ScalarMap ι) (x : ι → ℝ) :=
  ∑ i, s i * D2 s (PD i u) x

def D4 (s : ι → ℝ) (u : ScalarMap ι) (x : ι → ℝ) :=
  ∑ i, s i * D3 s (PD i u) x

theorem basis_sum (s : ι → ℝ) :
    (∑ i, s i • Pi.single i (1:ℝ) : ι → ℝ) = s := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne.symm]
  · simp

theorem ray_one (d : Differentiable ℝ u) (x s : ι → ℝ) :
    Diff (ray x s u) (ray x s (D1 s u)) := by
  intro t
  have h : HasDerivAt (fun r : ℝ => x+r • s) s t := by
    simpa using ((hasDerivAt_id' t).smul_const s).const_add x
  have e : D1 s u (x+t • s) = fderiv ℝ u (x+t • s) s := by
    have a := congrArg (fderiv ℝ u (x+t • s)) (basis_sum s)
    rw [map_sum] at a
    refine Eq.trans ?_ a
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,(directional d i).pd]
    rfl
  rw [show ray x s (D1 s u) t = _ from e]
  exact (d (x+t • s)).hasFDerivAt.comp_hasDerivAt t h

theorem ray_two (d : ContDiff ℝ 2 u) (x s : ι → ℝ) :
    Diff (ray x s (D1 s u)) (ray x s (D2 s u)) := by
  intro t
  have c (i : ι) := (regular_step (r := 1) d (by norm_num) (by norm_num) i).2
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i z => s i * ray x s (PD i u) z)
    (A' := fun i => s i * ray x s (D1 s (PD i u)) t)
    (fun i _ => (ray_one ((c i).differentiable (by norm_num)) x s t).const_mul (s i))

theorem ray_three (d : ContDiff ℝ 3 u) (x s : ι → ℝ) :
    Diff (ray x s (D2 s u)) (ray x s (D3 s u)) := by
  intro t
  have c (i : ι) := (regular_step (r := 2) d (by norm_num) (by norm_num) i).2
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i z => s i * ray x s (D1 s (PD i u)) z)
    (A' := fun i => s i * ray x s (D2 s (PD i u)) t)
    (fun i _ => (ray_two (c i) x s t).const_mul (s i))

theorem ray_four (d : ContDiff ℝ 4 u) (x s : ι → ℝ) :
    Diff (ray x s (D3 s u)) (ray x s (D4 s u)) := by
  intro t
  have c (i : ι) := (regular_step (r := 3) d (by norm_num) (by norm_num) i).2
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i z => s i * ray x s (D2 s (PD i u)) z)
    (A' := fun i => s i * ray x s (D3 s (PD i u)) t)
    (fun i _ => (ray_three (c i) x s t).const_mul (s i))

#print axioms ray_four

end NonLocalLib.Application.S12.Interpolation
