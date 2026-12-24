module

public import NonLocalLib.Kernel.Spectral
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Positivity

/-!
# Orthogonal truncation and error transfer

Estimate a partial sum and an omitted tail with respect to different data.
Only the two given series need converge. Neither completeness of the family
nor an ordering of the retained modes is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Spectral
open Filter Topology

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} {f a : ι → ℂ} {b u : E}

theorem partial_norm_le (hv : Orthonormal ℂ v)
    (hb : HasSum (fun i => f i • v i) b) (s : Finset ι) :
    ‖∑ i ∈ s, f i • v i‖ ≤ ‖b‖ := by
  change Tendsto (fun t : Finset ι => ∑ i ∈ t, f i • v i) atTop (𝓝 b) at hb
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hb.norm
  filter_upwards [eventually_ge_atTop s] with t ht
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [norm_sq hv]
  exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sq_nonneg _)

/-- A bound on the omitted coefficients relative to a second datum is enough.
The comparison datum may have arbitrary coefficients in the resolved modes. -/
theorem tail_le (hv : Orthonormal ℂ v) (hu : HasSum (fun i => a i • v i) u)
    (hb : HasSum (fun i => f i • v i) b) (s : Finset ι)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i ∉ s, ‖a i‖ ≤ B * ‖f i‖) :
    ‖u - ∑ i ∈ s, a i • v i‖ ≤ B * ‖b‖ := by
  classical
  change Tendsto (fun t : Finset ι => ∑ i ∈ t, a i • v i) atTop (𝓝 u) at hu
  apply le_of_tendsto_of_tendsto (hu.sub_const _).norm tendsto_const_nhds
  filter_upwards [eventually_ge_atTop s] with t ht
  change ‖(∑ i ∈ t, a i • v i) - ∑ i ∈ s, a i • v i‖ ≤ B * ‖b‖
  rw [← Finset.sum_sdiff_eq_sub ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (partial_norm_le hv hb (t \ s)) hB)
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq hv, mul_pow, norm_sq hv, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha i (Finset.mem_sdiff.mp hi).2) _

end NonLocalLib.Kernel.Spectral
