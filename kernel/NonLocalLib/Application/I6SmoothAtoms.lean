module

public import NonLocalLib.Application.I6MatrixEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Diagonal waves are admissible tests

Identify the classical Laplacian with the sum of coordinate derivatives and verify all face conditions on the complete system of sine waves.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
local notation "dx" => NonLocalLib.Kernel.BoxFlux.deriv

theorem dx_field (f : Field d) (j : Fin d) (x : Plane d) :
    dx j f.u x = f.grad x j := by
  rw [BoxFlux.deriv,first_dir,slope,real_inner_comm]
  exact comp_frame _ _

theorem dx_diag (f : Field d) (j : Fin d) (x : Plane d) :
    dx j (dx j f.u) x = curvature f (frame d j) x := by
  have he : dx j f.u = slope f (frame d j) := funext (first_dir f _)
  rw [he,BoxFlux.deriv,(second_dir f _ x).fderiv]
  rfl

theorem trace_lap (f : Field d) : traceD f.u = lap f := by
  funext x
  exact Finset.sum_congr rfl fun j _ => dx_diag f j x

namespace Axes
variable (E : Axes d)

theorem atom_smooth (k : Fin d → ℤ) : ContDiff ℝ ∞ (E.atom k) := by
  apply contDiff_prod (f := fun i x => Real.sin (k i * E.angle i x))
  intro i _
  have ha : ContDiff ℝ ∞ (E.angle i) :=
    ((contDiff_const.mul (innerSL ℝ (frame d i)).contDiff).sub contDiff_const)
  exact ((contDiff_const (c := (k i:ℝ))).mul ha).sin

theorem atom_edge (k : Fin d → ℤ) (j : Fin d) : E.faceZero j (E.atom k) := by
  intro x h
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rcases h with h|h
  · rw [h,mul_zero,Real.sin_zero]
  rw [h,Real.sin_int_mul_pi]

theorem atom_test (k : Fin d → ℤ) :
    ∃ f : Field d, f.u = E.atom k ∧ Test E f.u ∧ ∀ x, lap f x = -E.eigen k * f.u x := by
  obtain ⟨f,hf,hg,_⟩ := E.partial_exists k Finset.univ
  have he : f.u = E.atom k := funext hf
  refine ⟨f,he,⟨he.symm ▸ E.atom_smooth k,he.symm ▸ E.atom_edge k,?_⟩,?_⟩
  · intro i j x hx
    rw [dx_diag,hg _ (Finset.mem_univ _) x,he,E.atom_edge k i x hx,mul_zero]
  intro x
  rw [lap,eigen,← Finset.sum_neg_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => hg i hi x

#print axioms atom_test

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
