module

public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B2 · Galerkin approximation along simultaneous mesh and horizon limits

A related estimate for a fixed ambient energy space. The index may
encode both a mesh and a position-dependent interaction radius. The
numerical experiments in the paper are not reproduced.
-/

@[expose] public section

open NonLocalLib.Kernel Filter Topology

noncomputable section

namespace NonLocalLib.Application.B2Galerkin

-- claim: B2-result-4@1
/-- Model of asymptotic compatibility. Assume uniform stability only on
the trial spaces, ambient continuity, approximants converging to the
local solution, and a residual bound tending to zero on trial tests
along the chosen path. Derive a two-term error estimate and convergence
of the discrete solutions. No rate for the actual localized kernels
or claim about the reported finite element computations is inferred. -/
theorem simultaneous {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter ι} (A : ι → H →L[ℝ] H →L[ℝ] ℝ) (W : ι → Submodule ℝ H)
    (f : ι → H → ℝ) (u : H) (v y : ι → H) (η : ι → ℝ)
    (c M : ℝ) (hc : 0 < c) (hm : 0 ≤ M) (hη : ∀ i, 0 ≤ η i)
    (coercive : ∀ i w, w ∈ W i → c * ‖w‖ ^ 2 ≤ A i w w)
    (bounded : ∀ i z w, w ∈ W i → |A i z w| ≤ M * ‖z‖ * ‖w‖)
    (consistent : ∀ i w, w ∈ W i → |A i u w - f i w| ≤ η i * ‖w‖)
    (trial : ∀ i, y i ∈ W i) (solve : ∀ i w, w ∈ W i → A i (y i) w = f i w)
    (approx : ∀ i, v i ∈ W i) (hv : Tendsto v l (𝓝 u)) (he : Tendsto η l (𝓝 0)) :
    (∀ i, ‖y i - u‖ ≤ (M * ‖v i - u‖ + η i) / c + ‖v i - u‖) ∧
      Tendsto y l (𝓝 u) := by
  have estimate (i : ι) : ‖y i - u‖ ≤ (M * ‖v i - u‖ + η i) / c + ‖v i - u‖ := by
    let e := y i - v i
    have hw : e ∈ W i := (W i).sub_mem (trial i) (approx i)
    have bound : ‖e‖ ≤ (M * ‖v i - u‖ + η i) / c := by
      apply Variational.norm_le_div_of_energy e hc (add_nonneg
        (mul_nonneg hm (norm_nonneg _)) (hη i))
      apply (coercive _ _ hw).trans
      have first := (abs_le.mp (bounded i (v i - u) e hw)).1
      have second := (abs_le.mp (consistent i e hw)).1
      have eq : A i e e = f i e - A i (v i) e := by
        change A i (y i - v i) e = _
        simp [solve i e hw]
      have eq' : A i (v i - u) e = A i (v i) e - A i u e := by simp
      linarith only [eq, eq', first, second]
    simpa only [dist_eq_norm] using (dist_triangle (y i) (v i) u).trans
      (add_le_add_left (show dist (y i) (v i) ≤ _ by rw [dist_eq_norm]; exact bound) _)
  refine ⟨estimate, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => norm_nonneg _) estimate
  have h := tendsto_iff_norm_sub_tendsto_zero.mp hv
  simpa using ((((h.const_mul M).add he).div_const c).add h)

#print axioms simultaneous

end NonLocalLib.Application.B2Galerkin
