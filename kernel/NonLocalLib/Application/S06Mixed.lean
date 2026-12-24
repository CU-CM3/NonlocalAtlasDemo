module

public import NonLocalLib.Application.S06Corrected
import Mathlib.Tactic.Positivity

/-!
# S06 · Approximation along a specified refinement family

See the SAND2017-10571J review manuscript, §§4.1 and 6. The paper
presents the mixed computation as preliminary. This result adds
explicit sufficient conditions and does not infer those conditions
for arbitrary local and nonlocal operators.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S06.Mixed
open NonLocalLib.Kernel.Variational Metric Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
  (H : Submodule ℝ E) (f : StrongDual ℝ E)
  {c C a M : ℝ}

lemma unique (W : Submodule ℝ E) [CompleteSpace W] [CompleteSpace (corrected B hB H W)]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : IsCoercive A) (y : E) :
    (y - lift B hB W f ∈ corrected B hB H W ∧
      ∀ w ∈ corrected B hB H W, A y w = f w) ↔ y = approximation B hB H W f A hA := by
  constructor
  · rintro ⟨hy,eq⟩
    have mem := (corrected B hB H W).sub_mem hy (space B hB H W f A hA)
    rw [sub_sub_sub_cancel_right] at mem
    let z := approximation B hB H W f A hA
    have h : A (y-z) (y-z) = 0 := by
      rw [map_sub A y z]
      change A y (y-z) - A z (y-z) = 0
      rw [eq _ mem]
      exact sub_eq_zero.mpr (fine A hA (corrected B hB H W) f _ _ mem).symm
    obtain ⟨q,hq,hco⟩ := hA
    have b := hco (y-z)
    rw [h] at b
    by_contra ne
    have nz : y-z ≠ 0 := sub_ne_zero.mpr ne
    exact (not_lt.mpr b) (by positivity)
  · rintro rfl
    exact ⟨space B hB H W f A hA,fun _ h => fine A hA _ _ _ _ h⟩

variable [CompleteSpace E]

-- claim: S06-result-2@2
/-- Consistency on the fixed exact solution and approximation of its
fine component suffice along the specified family of corrected spaces. -/
theorem convergence {ι : Type*} {l : Filter ι} (W : ι → Submodule ℝ E)
    [∀ i, CompleteSpace (W i)] [∀ i, CompleteSpace (corrected B hB H (W i))]
    (A : ι → E →L[ℝ] E →L[ℝ] ℝ) (hA : ∀ i, IsCoercive (A i))
    (hc : 0 < c) (hC : 0 < C)
    (lower : ∀ v, c * ‖v‖^2 ≤ B v v)
    (upper : ∀ v w, |B v w| ≤ C * ‖v‖ * ‖w‖)
    (ha : 0 < a) (hM : 0 < M)
    (low : ∀ i v, a * ‖v‖^2 ≤ A i v v)
    (up : ∀ i v w, |A i v w| ≤ M * ‖v‖ * ‖w‖)
    (x : E) (hx : x ∈ H)
    (happ : Tendsto (fun i => infDist (solve B hB f - x) (W i : Set E)) l (𝓝 0))
    (cons : Tendsto (fun i => ‖f-A i (solve B hB f)‖) l (𝓝 0)) :
    (∀ i y, (y - lift B hB (W i) f ∈ corrected B hB H (W i) ∧
      ∀ w ∈ corrected B hB H (W i), A i y w = f w) ↔
      y = approximation B hB H (W i) f (A i) (hA i)) ∧
    Tendsto (fun i => approximation B hB H (W i) f (A i) (hA i)) l (𝓝 (solve B hB f)) := by
  refine ⟨fun i => unique B hB H f (W i) (A i) (hA i),?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have bound := ((happ.const_mul (C/c)).const_mul (1+M/a)).add (cons.div_const a)
  rw [mul_zero,mul_zero,zero_div,zero_add] at bound
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
    estimate B hB H (W i) f (A i) (hA i) hc hC lower upper ha hM
      (low i) (up i) x hx) bound

#print axioms convergence
end NonLocalLib.Application.S06.Mixed
