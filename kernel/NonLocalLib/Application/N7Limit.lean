module
public import NonLocalLib.Kernel.Variational

/-!
# N7 · Simultaneous limits for conforming approximations

Du and Yin, §3(ii), p. 9. The abstract model below uses uniform
continuity and coercivity in one norm. It does not claim these constants
for the paper's rescaled kernels.
-/
@[expose] public section
noncomputable section
open Filter Topology NonLocalLib.Kernel
namespace NonLocalLib.Application.N7Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- claim: N7-result-1@1
/-- As the horizon and mesh shrink along any common sequence, suppose
the continuum solutions tend to the local solution, which itself can be
approximated from the trial spaces. For uniformly stable forms, testing
the exact and discrete equations then yields the same limit without an
imposed ratio between the two scales. This is a sufficient-condition
model for compatibility. The dimension-specific rates are separate. -/
theorem simultaneous {u : E} {uδ uh v : ℕ → E} {c M : ℝ}
    (hc : 0 < c) (hM : 0 < M) (a : ℕ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : ℕ → E → ℝ) (W : ℕ → Submodule ℝ E)
    (coercive : ∀ n x, c * ‖x‖ ^ 2 ≤ a n x x)
    (bound : ∀ n x y, |a n x y| ≤ M * ‖x‖ * ‖y‖)
    (eq : ∀ n w, a n (uδ n) w = b n w) (hw : ∀ n, uh n ∈ W n)
    (disc : ∀ n w, w ∈ W n → a n (uh n) w = b n w) (hv : ∀ n, v n ∈ W n)
    (continuum : Tendsto uδ atTop (𝓝 u)) (dense : Tendsto v atTop (𝓝 u)) :
    Tendsto uh atTop (𝓝 u) := by
  have h : Tendsto (fun n => M / c * ‖v n - uδ n‖) atTop (𝓝 0) := by
    simpa using ((dense.sub continuum).norm.const_mul (M / c))
  have hd : Tendsto (fun n => uh n - uδ n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) ?_ h
    intro n
    exact Variational.cea (a n) (b n) (uδ n) (uh n) (W n) c M hc hM (coercive n)
      (bound n) (eq n) (hw n) (disc n) (v n) (hv n)
  simpa using hd.add continuum

#print axioms simultaneous
end NonLocalLib.Application.N7Limit
