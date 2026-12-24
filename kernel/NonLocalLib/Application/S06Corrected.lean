module

public import NonLocalLib.Application.S06Perturbation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# S06 · A conditional estimate for mixed-locality Galerkin approximation

The nonlocal fine solve uses B. Only the global corrected Galerkin
solve uses A. The load shift appears once, independent of the number
of coarse basis functions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S06.Mixed
open NonLocalLib.Kernel.Variational Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
  (H W : Submodule ℝ E) [CompleteSpace W] (f : StrongDual ℝ E)
  (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : IsCoercive A)
  {c C a M : ℝ}

def corrected := H.map (linearPart B hB W).toLinearMap

def lift : E := (galerkin B hB W f : E)

variable [CompleteSpace (corrected B hB H W)]

def approximation : E := reconstruct A hA (corrected B hB H W) f (lift B hB W f)

lemma space : approximation B hB H W f A hA - lift B hB W f ∈ corrected B hB H W := by
  unfold approximation reconstruct
  rw [add_sub_cancel_left]
  exact Subtype.property _

lemma perturbed (ha : 0 < a) (hM : 0 < M)
    (low : ∀ v, a * ‖v‖^2 ≤ A v v)
    (up : ∀ v w, |A v w| ≤ M * ‖v‖ * ‖w‖)
    (u x : E) (hx : x ∈ H) :
    ‖approximation B hB H W f A hA - u‖ ≤
      (1+M/a)*‖reconstruct B hB W f x - u‖ + ‖f-A u‖/a := by
  have hmem : reconstruct B hB W f x - lift B hB W f ∈ corrected B hB H W := by
    rw [affine,lift,add_sub_cancel_right]
    exact ⟨x,hx,rfl⟩
  apply coarse_error A f ha hM low up
  have h := (corrected B hB H W).sub_mem (space B hB H W f A hA) hmem
  rw [sub_sub_sub_cancel_right] at h
  exact fine A hA (corrected B hB H W) f _ _ h

variable [CompleteSpace E]

theorem estimate (hc : 0 < c) (hC : 0 < C)
    (lower : ∀ v, c * ‖v‖^2 ≤ B v v)
    (upper : ∀ v w, |B v w| ≤ C * ‖v‖ * ‖w‖)
    (ha : 0 < a) (hM : 0 < M)
    (low : ∀ v, a * ‖v‖^2 ≤ A v v)
    (up : ∀ v w, |A v w| ≤ M * ‖v‖ * ‖w‖)
    (x : E) (hx : x ∈ H) :
    ‖approximation B hB H W f A hA - solve B hB f‖ ≤
      (1+M/a)*((C/c)*infDist (solve B hB f - x) (W : Set E)) +
      ‖f-A (solve B hB f)‖/a := by
  refine (perturbed B hB H W f A hA ha hM low up _ x hx).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (fine_error B hB W f hc hC lower upper x) (by positivity)) _

end NonLocalLib.Application.S06.Mixed
