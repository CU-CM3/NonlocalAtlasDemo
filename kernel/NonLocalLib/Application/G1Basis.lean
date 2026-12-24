module

public import NonLocalLib.Application.G1
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# G1 · Exact residuals on the window and on the full pixel grid

Buades, Coll and Morel (2005), pp. 505–507. For any finite real
basis, the coordinates are those of the inverse synthesis map.
No orthonormality assumption is needed for these two identities.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1Basis
open NonLocalLib.Application.G1 Finset

variable {ι X : Type*} [Fintype ι]

/-- The coordinate transform for an image restricted to a window.
A whole grid is the special case in which X contains all its pixels. -/
def transform (b : Module.Basis ι ℝ (X → ℝ)) (v : X → ℝ) (f : ℝ → ℝ) : X → ℝ :=
  ∑ j, f (b.repr v j) • b j

theorem at_zero (z : ℝ) : empirical 0 z = z := by
  by_cases h : z = 0
  · simp [h, empirical]
  · simp [empirical, h]

-- claim: G1-t3-3@2
/-- Theorem 3.3. Take X to be the selected window, i its center and
v the restricted image. Subtract empirical Wiener synthesis from v(i),
retaining a coefficient of magnitude exactly μ in the second sum.
The zero-input contribution is zero even at zero threshold. -/
theorem empirical_pixel (b : Module.Basis ι ℝ (X → ℝ)) (v : X → ℝ) (i : X)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    let a := b.repr v
    v i - transform b v (empirical μ) i =
      (∑ j ∈ univ.filter (fun j => |a j| < μ), a j * b j i) +
       ∑ j ∈ univ.filter (fun j => μ ≤ |a j|), μ^2 * a j * b j i / (a j)^2 := by
  intro a
  rcases hμ.eq_or_lt with h | h
  · subst μ
    have same : transform b v (empirical 0) = v := by
      unfold transform
      simp only [at_zero]
      exact b.sum_repr v
    have nn (j : ι) : ¬ |a j| < 0 := not_lt.mpr (abs_nonneg (a j))
    simp [same, nn]
  have eq := window (fun j => b j i) (fun j => a j) h
  have recover : synthesis (fun j => b j i) (fun j => a j) = v i := by
    simpa only [synthesis, a, Finset.sum_apply, Pi.smul_apply] using congrFun (b.sum_repr v) i
  rw [recover] at eq
  simpa only [transform, synthesis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
    using eq

#print axioms empirical_pixel

-- claim: G1-t3-4@2
/-- Theorem 3.4 with the strict retention rule from p. 506.
Reconstructing after retaining only coefficients strictly above μ
removes every coefficient of magnitude at most μ, including ties. -/
theorem hard_image (b : Module.Basis ι ℝ (X → ℝ)) (u : X → ℝ) (μ : ℝ) :
    u - transform b u (fun z => if μ < |z| then z else 0) =
      ∑ j ∈ univ.filter (fun j => |b.repr u j| ≤ μ), b.repr u j • b j := by
  conv_lhs => lhs; rw [← b.sum_repr u]
  unfold transform
  rw [← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : μ < |b.repr u i|
  · simp [h, h.not_ge]
  · simp [h, le_of_not_gt h]

#print axioms hard_image

-- claim: G1-t3-5@2
/-- Theorem 3.5 with equality included in the lower sum.
Taking the signed excess above the threshold as the retained
coefficient gives the full signed coefficient back at a tie. -/
theorem soft_image (b : Module.Basis ι ℝ (X → ℝ)) (u : X → ℝ) (μ : ℝ) :
    let a := b.repr u
    u - transform b u (fun z => if μ < |z| then z - μ * Real.sign z else 0) =
      (∑ j ∈ univ.filter (fun j => |a j| ≤ μ), a j • b j) +
        μ • ∑ j ∈ univ.filter (fun j => μ < |a j|), Real.sign (a j) • b j := by
  intro a
  conv_lhs => lhs; rw [← b.sum_repr u]
  unfold transform a
  rw [← sum_sub_distrib, sum_filter, sum_filter, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : μ < |b.repr u i|
  · simp [h, h.not_ge, sub_smul, mul_smul]
  · simp [h, le_of_not_gt h]

#print axioms soft_image

end NonLocalLib.Application.G1Basis
