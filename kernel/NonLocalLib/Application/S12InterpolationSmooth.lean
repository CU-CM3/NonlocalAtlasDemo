module

public import NonLocalLib.Application.S12InterpolationAxes
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Coordinate derivative chains from C⁴ regularity

An ordinary C⁴ function on a finite Cartesian power of ℝ
supplies every ordered partial derivative used below,
including repeated and mixed derivatives. No derivatives
of the sampled values themselves are assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

open scoped ContDiff

variable [Fintype ι]

omit [Fintype ι] in
theorem update_deriv (i : ι) (x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => update x i s) (Pi.single i (1:ℝ)) t := by
  apply hasDerivAt_pi.mpr
  intro k
  by_cases he : k = i
  · subst k
    simpa using hasDerivAt_id' t
  simpa only [update_of_ne he,Pi.single_eq_of_ne he] using hasDerivAt_const t (x k)

theorem directional (c : Differentiable ℝ u) (i : ι) :
    Partial i u (fun y => fderiv ℝ u y (Pi.single i 1)) := by
  intro x t
  exact (c (update x i t)).hasFDerivAt.comp_hasDerivAt t (update_deriv i x t)

theorem regular_step {n r : ℕ∞ω} (c : ContDiff ℝ n u) (ne : n ≠ 0)
    (ord : r+1 ≤ n) (i : ι) :
    Partial i u (PD i u) ∧ ContDiff ℝ r (PD i u) := by
  have d := directional (c.differentiable ne) i
  rw [d.pd]
  exact ⟨d,(c.fderiv_right ord).clm_apply contDiff_const⟩

structure Regular (u : ScalarMap ι) : Prop where
  one : ∀ i, Partial i u (PD i u)
  two : ∀ i j, Partial j (PD i u) (PD j (PD i u))
  three : ∀ i j k, Partial k (PD j (PD i u)) (PD k (PD j (PD i u)))
  four : ∀ i j k l, Partial l (PD k (PD j (PD i u))) (PD l (PD k (PD j (PD i u))))

theorem smooth (c : ContDiff ℝ 4 u) : Regular u := by
  have a (i : ι) := regular_step (r := 3) c (by norm_num) (by norm_num) i
  have b (i j : ι) := regular_step (r := 2) (a i).2 (by norm_num) (by norm_num) j
  have d (i j k : ι) := regular_step (r := 1) (b i j).2 (by norm_num) (by norm_num) k
  exact ⟨fun i => (a i).1,fun i j => (b i j).1,fun i j k => (d i j k).1,
    fun i j k l => (regular_step (r := 0) (d i j k).2 (by norm_num) (by simp) l).1⟩

#print axioms smooth

end NonLocalLib.Application.S12.Interpolation
