module

public import NonLocalLib.Application.S06
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S06 · Fine reconstruction and a change of coarse bilinear form

The manuscript uses nonlocal fine problems and a local solve in §6.
Keep the load shift in the affine trial space separate from the
homogeneous test space. Two estimates track approximation of the
fine correction and the model residual at the reference solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S06.Mixed
open NonLocalLib.Kernel.Variational Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
  (W : Submodule ℝ E) [CompleteSpace W] (f : StrongDual ℝ E)
  {c M : ℝ}

theorem fine_error (hc : 0 < c) (hM : 0 < M)
    (lower : ∀ v, c * ‖v‖^2 ≤ B v v)
    (upper : ∀ v w, |B v w| ≤ M * ‖v‖ * ‖w‖) (x : E) :
    ‖reconstruct B hB W f x - solve B hB f‖ ≤
      (M/c) * infDist (solve B hB f - x) (W : Set E) := by
  have h := galerkin_bound B hB W (f-B x) hc hM lower upper
  have eq : solve B hB f - x = solve B hB (f-B x) := by
    apply eq_solve
    intro y
    rw [map_sub]
    change B (solve B hB f) y - B x y = f y - B x y
    rw [solve_apply]
  rw [← eq] at h
  unfold reconstruct
  convert h using 2
  abel

omit [CompleteSpace E] in
lemma coarse_error (hc : 0 < c) (hM : 0 < M)
    (lower : ∀ v, c * ‖v‖^2 ≤ B v v)
    (upper : ∀ v w, |B v w| ≤ M * ‖v‖ * ‖w‖)
    (u x z : E) (he : B z (z-x) = f (z-x)) :
    ‖z-u‖ ≤ (1+M/c) * ‖x-u‖ + ‖f-B u‖/c := by
  let e := z-x
  have eq : B e e = (f-B u) e + B (u-x) e := by
    unfold e
    rw [map_sub B z x,map_sub B u x]
    change B z (z-x) - B x (z-x) =
      f (z-x) - B u (z-x) + (B u (z-x) - B x (z-x))
    rw [he]
    ring
  have b : c*‖e‖^2 ≤ (‖f-B u‖ + M*‖x-u‖) * ‖e‖ := by
    refine (lower e).trans ?_
    rw [eq,add_mul]
    apply add_le_add
    · have v := (f-B u).le_opNorm e
      rw [Real.norm_eq_abs] at v
      exact (le_abs_self _).trans v
    · rw [norm_sub_rev x u]
      exact (le_abs_self _).trans (upper _ _)
  have est := norm_le_div_of_energy e hc (by positivity) b
  have tri : ‖z-u‖ ≤ ‖e‖ + ‖x-u‖ := by
    simpa only [e,dist_eq_norm] using dist_triangle z x u
  apply (tri.trans (add_le_add_left est _)).trans
  exact le_of_eq (by ring)

end NonLocalLib.Application.S06.Mixed
