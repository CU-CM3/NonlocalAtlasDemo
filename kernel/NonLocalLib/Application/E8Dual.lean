module

public import NonLocalLib.Kernel.Flow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# E8 · Monotone dissipation in the dual energy metric

Bonforte, Sire and Vázquez, Theorem 2.2, (13), p. 5 of the 2015
journal PDF. Work with real-valued representatives for the pairings.
-/

public section
namespace NonLocalLib.Application.E8Dual
open MeasureTheory Set

-- claim: E8-t2-2@1
/-- Contraction (13) for Hilbert-valued trajectories satisfying the
dual energy identity. The monotone constitutive law gives the sign
of dissipation without a strict lower derivative bound. Continuous
paths, interior strong derivatives of their difference and the dual
pairing identity are assumed. Existence and compactness are not claimed. -/
theorem contraction {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace X] (μ : Measure X)
    (u v : ℝ → H) (f g : ℝ → X → ℝ) {φ : ℝ → ℝ} (hm : Monotone φ)
    {T : ℝ} (ht : 0 ≤ T) (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (_integrable : ∀ t ∈ Ioo 0 T, Integrable (fun x => (φ (f t x) - φ (g t x)) * (f t x - g t x)) μ)
    (hd : ∀ t ∈ Ioo 0 T, ∃ w, HasDerivAt (u - v) w t ∧
      inner ℝ (u t - v t) w =
        -(∫ x, (φ (f t x) - φ (g t x)) * (f t x - g t x) ∂μ)) :
    ‖u T - v T‖ ≤ ‖u 0 - v 0‖ := by
  have sign (t : ℝ) (x : X) :
      0 ≤ (φ (f t x) - φ (g t x)) * (f t x - g t x) := by
    rcases le_total (g t x) (f t x) with h|h
    · exact mul_nonneg (sub_nonneg.mpr (hm h)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h)) (sub_nonpos.mpr h)
  have h := NonLocalLib.Kernel.Flow.decay (β := 0) ht (u - v) (hu.sub hv) (by
    intro t h
    obtain ⟨w, hw, eq⟩ := hd t h
    refine ⟨w, hw, ?_⟩
    rw [Pi.sub_apply, eq, neg_zero, zero_mul]
    exact neg_nonpos.mpr (integral_nonneg (sign t)))
  simpa using h

#print axioms contraction

open Filter Topology Real

-- claim: E8-t5-2@1
/-- Upper estimate only. If the rescaled positive-time profiles are
monotone and converge pointwise to a stationary profile, any upper
bound on its m-th power by the first eigenfunction descends to the
instantaneous solution with the stated time and space exponents.
Neither stationary comparison nor the disputed lower estimate is proved. -/
theorem upper_from_profile {X : Type*} {S Φ : X → ℝ} {m B : ℝ} (hm : 1 < m)
    (u : ℝ → X → ℝ) (x : X) (hs : 0 ≤ S x) (hb : 0 ≤ B) (hp : 0 ≤ Φ x)
    (bound : S x ^ m ≤ B * Φ x)
    (scale : MonotoneOn (fun t : ℝ => t ^ (m-1)⁻¹ * u t x) (Ioi 0))
    (limit : Tendsto (fun t : ℝ => t ^ (m-1)⁻¹ * u t x) atTop (𝓝 (S x)))
    {t : ℝ} (ht : 0 < t) :
    u t x ≤ (B ^ m⁻¹ * Φ x ^ m⁻¹) / t ^ (m-1)⁻¹ := by
  have hm0 := zero_lt_one.trans hm
  have h := rpow_le_rpow (rpow_nonneg hs m) bound (inv_pos.mpr hm0).le
  rw [rpow_rpow_inv hs hm0.ne', mul_rpow hb hp] at h
  rw [le_div_iff₀ (rpow_pos_of_pos ht _), mul_comm]
  refine le_trans (ge_of_tendsto limit ?_) h
  filter_upwards [eventually_ge_atTop t] with v hv
  exact scale ht (ht.trans_le hv) hv

#print axioms upper_from_profile

end NonLocalLib.Application.E8Dual
