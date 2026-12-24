module

public import NonLocalLib.Application.M7
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M7Time
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

-- claim: M7-result-5@1
/-- Theorem 4.1, (4.3). From comparison with the previous state in
each discrete obstacle minimization, telescope the dual-norm time
derivative bound for the linear interpolant. Here V and W give the
spatial energy norm and the L² norm respectively. Existence of the
minimizers and a mesh-independent bound for W are separate. -/
theorem timeDerivative (u : ℕ → H) (V W : ℕ → ℝ) (N : ℕ)
    {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ)
    (hmin : ∀ k < N,
      ‖u (k+1)-u k‖^2 / (2*τ) ≤ V k^2 / 2 - V (k+1)^2 / 2 -
        c/2 * (W k)^2 + c/2 * (W (k+1))^2) :
    (∑ k ∈ Finset.range N, τ * ‖τ⁻¹ • (u (k+1)-u k)‖^2) ≤ V 0^2 + c * (W N)^2 := by
  let E (k : ℕ) := V k^2 - c * (W k)^2
  calc
    _ ≤ ∑ k ∈ Finset.range N, (E k - E (k+1)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ),
        show τ * (τ⁻¹ * ‖u (k+1)-u k‖)^2 =
          2 * (‖u (k+1)-u k‖^2 / (2*τ)) by field_simp]
      unfold E
      linarith only [hmin k (Finset.mem_range.mp hk)]
    _ = E 0 - E N := Finset.sum_range_sub' E N
    _ ≤ _ := by
      unfold E
      linarith only [sq_nonneg (V N), mul_nonneg hc (sq_nonneg (W 0))]
#print axioms timeDerivative

-- claim: M7-result-5@1
/-- Theorem 4.1, (4.4). Given a strongly converging affine interpolant
in the time-integrated dual space H and an O(τ) distance to the step
function, pass the obstacle complementarity pairing to the limit.
Use a bounded weakly converging family of multipliers on H. The sign
chooses either obstacle. Compactness, the multiplier estimates and
the remaining equations of the weak solution are separate. -/
theorem complementary {a u : ℕ → H} {v c : H} {τ : ℕ → ℝ} {C M : ℝ}
    (sign : ℝ) (p : ℕ → H →L[ℝ] ℝ) (q : H →L[ℝ] ℝ)
    (ha : Tendsto a atTop (𝓝 v)) (ht : Tendsto τ atTop (𝓝 0))
    (hd : ∀ n, ‖u n - a n‖ ≤ C * τ n)
    (hp : ∀ n, ‖p n‖ ≤ M)
    (hw : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (q z)))
    (he : ∀ n, p n (c - sign • u n) = 0) :
    Tendsto u atTop (𝓝 v) ∧ q (c - sign • v) = 0 := by
  have hdiff : Tendsto (fun n => u n - a n) atTop (𝓝 0) :=
    squeeze_zero_norm hd (by simpa using ht.const_mul C)
  have hu : Tendsto u atTop (𝓝 v) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add ha
  refine ⟨hu, ?_⟩
  have hz : Tendsto (fun n => p n (u n - v)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => M*‖u n-v‖) (fun n =>
      ((p n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hp n) (norm_nonneg _))) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul M
  have hlim := hw (c - sign • v)
  apply tendsto_nhds_unique hlim
  have hzero : Tendsto (fun n => sign * p n (u n - v)) atTop (𝓝 0) := by
    simpa using hz.const_mul sign
  refine hzero.congr' (Eventually.of_forall fun n => ?_)
  have h := he n
  simp only [map_sub, map_smul, smul_eq_mul] at h ⊢
  linarith only [h]
#print axioms complementary

end NonLocalLib.Application.M7Time
