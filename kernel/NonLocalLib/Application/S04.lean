module

public import NonLocalLib.Kernel.CircleQuadrature

/-!
# Unit-circle model of inverse-transform quadrature

S04, Zheng, Hu, Du and Zhang, *SIAM J. Sci. Comput.* 39 (2017),
A1951–A1968. Source locator: publisher abstract only.
https://epubs.siam.org/doi/10.1137/16M1090107

The abstract identifies trapezoidal quadrature for inverse z-transform
contours. The specific contour, coefficient class and sample errors
below belong to this independent example. No assumptions on the
paper's transform, mesh, boundary conditions or rate are inferred.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S04
open NonLocalLib.Kernel.CircleQuadrature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a : ℤ → E} {N : ℕ} {ε : ℝ}

/-- Perturbations of the transform values contribute at most their
maximum norm on the sampling nodes. -/
theorem sample_error {F G : Turn → E} (hn : 0 < N) (m : ℤ)
    (he : ∀ j < N, ‖G (j • step N) - F (j • step N)‖ ≤ ε) :
    ‖trapezoid N m G - trapezoid N m F‖ ≤ ε := by
  unfold trapezoid
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    _ ≤ ∑ _j ∈ Finset.range N, (N : ℝ)⁻¹ * ε := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← smul_sub, norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
      simpa using mul_le_mul_of_nonneg_left (he j (Finset.mem_range.mp hj))
        (show 0 ≤ (N : ℝ)⁻¹ by positivity)
    _ = ε := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hN, one_mul]

-- claim: S04-result-2@1
/-- Independent model of the trapezoidal inverse z-transform step
named in the publisher abstract. Parametrize the unit circle by
z = exp(-2πix). For an absolutely convergent bilateral Laurent series
with a geometric coefficient envelope, the N-node error is at most
the sample error plus the two geometric alias tails. The contour and
envelope are added assumptions. Neither the article's specific
algorithm nor the discrete boundary elimination is verified. -/
theorem inverse_z_error [CompleteSpace E] (ha : Summable fun k => ‖a k‖)
    (hn : 0 < N) (m : ℤ) {C q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hb : ∀ k : ℤ, ‖a k‖ ≤ C * q ^ (k-m).natAbs)
    {G : Turn → E} (he : ∀ j < N, ‖G (j • step N) - series a (j • step N)‖ ≤ ε) :
    ‖trapezoid N m G -
      (∫ x : ℝ in (0 : ℝ)..1, AddCircle.fourier (-m) (x : Turn) • series a x)‖ ≤
      ε + 2 * C * q ^ N / (1 - q ^ N) := by
  rw [inversion ha]
  have h := dist_triangle (trapezoid N m G) (trapezoid N m (series a)) (a m)
  simp only [dist_eq_norm] at h
  exact h.trans (add_le_add (sample_error hn m he) (geometric_error ha hn m hq hq' hb))

#print axioms inverse_z_error

end NonLocalLib.Application.S04
