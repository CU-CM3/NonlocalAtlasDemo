module

public import NonLocalLib.Kernel.Horizon
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Ring

/-!
# A heterogeneous radius collapsing on a coupling surface

The horizon depends on the evaluation point. This tests the normalized
radial row operator. A symmetric variational coupling can have additional
terms when the horizon also depends on the other endpoint of a bond.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology Laplacian
open scoped ContDiff Classical
open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.Horizon

namespace NonLocalLib.Application.B2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Use the local operator outside the designated nonlocal region. -/
def coupled (S : Set E) (k : ℝ → ℝ) (v : E → ℝ) (r : E → ℝ) (x : E) :=
  if x ∈ S then diffusion k v (r x) x else -(Δ v) x

-- claim: B2-result-2@1
/-- Abstract-only model of interface localization. For a one-sided
position-dependent horizon bounded by distance to an interface, prove
a pointwise error proportional to that distance and continuity across
the interface. This uses a radial row kernel on the full extension.
The symmetric two-endpoint variational model, trace matching and flux
conditions in the paper remain unverified. -/
theorem localization {k : ℝ → ℝ} (p : Profile E k)
    {v : E → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (S Γ : Set E) (r : E → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (radius : ∀ y ∈ S, 0 < r y ∧ r y ≤ C * infDist y Γ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ y, |coupled S k v r y - (-(Δ v) y)| ≤ K * infDist y Γ) ∧
      ∀ x ∈ Γ, coupled S k v r x = -(Δ v) x ∧ ContinuousAt (coupled S k v r) x := by
  obtain ⟨M, b⟩ := bounds hv hc
  let K := M * C * finrank ℝ E
  have pos : 0 ≤ K := mul_nonneg (mul_nonneg b.nonneg hC) (Nat.cast_nonneg _)
  have bound (y : E) : |coupled S k v r y - (-(Δ v) y)| ≤ K * infDist y Γ := by
    unfold coupled
    split
    · rename_i hy
      apply (rate p b (radius y hy).1 y).trans
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (radius y hy).2 b.nonneg) (Nat.cast_nonneg _))
      unfold K
      exact le_of_eq (by ring)
    · rw [sub_self, abs_zero]
      exact mul_nonneg pos infDist_nonneg
  refine ⟨K, pos, bound, ?_⟩
  intro x hx
  have zero := infDist_zero_of_mem hx
  have agree := bound x
  rw [zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at agree
  refine ⟨agree, ?_⟩
  have residual : Tendsto (fun y => coupled S k v r y - (-(Δ v) y)) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun y => K * infDist y Γ)
    · simpa only [Real.norm_eq_abs] using bound
    · simpa only [zero, mul_zero] using ((continuous_infDist_pt Γ).tendsto x).const_mul K
  rw [ContinuousAt, agree]
  simpa only [sub_add_cancel, zero_add] using residual.add ((continuous_laplacian b).tendsto x).neg

#print axioms localization

end NonLocalLib.Application.B2
