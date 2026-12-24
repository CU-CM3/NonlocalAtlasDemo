module

public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P5 · Approximation in L² and the compact perturbation criterion

Two operator models motivated by the archived manuscript. The space H
models all fields, V the interior fields. The kernel-specific estimates
are hypotheses. The archival PDF has no locally verified digest.
-/

@[expose] public section

open Filter Topology Set Metric
noncomputable section

namespace NonLocalLib.Application.P5Compact

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

-- claim: P5-result-6@1
/-- Model for Theorem 3.4. Assume a bounded interior solver L⁻¹, a compact
restricted convolution C, and an equation L K = C − m R, with R the
restriction and J its zero-extension right inverse. The interior space
must be infinite dimensional. Compactness of K is equivalent to zero
mass. No integral representation or convolution compactness is derived. -/
theorem zeroMass (L : V ≃L[ℝ] V) (C K R : H →L[ℝ] V) (J : V →L[ℝ] H)
    (m : ℝ) (hdim : ¬FiniteDimensional ℝ V) (hC : IsCompactOperator C)
    (hRJ : ∀ v, R (J v) = v) (hK : ∀ u, L (K u) = C u - m • R u) :
    IsCompactOperator K ↔ m = 0 := by
  constructor
  · intro hk
    by_contra hm
    have hi := ((hC.sub (hk.clm_comp L.toContinuousLinearMap)).smul m⁻¹).comp_clm J
    have eq : (m⁻¹ • ((C : H → V) - (L.toContinuousLinearMap ∘ K))) ∘ J =
        (id : V → V) := by
      funext v
      change m⁻¹ • (C (J v) - L (K (J v))) = v
      rw [hK, sub_sub_cancel, hRJ, inv_smul_smul₀ hm]
    rw [eq] at hi
    exact hdim (isCompactOperator_id_iff_finiteDimensional.mp hi)
  · rintro rfl
    have eq : (K : H → V) = L.symm.toContinuousLinearMap ∘ C := by
      funext u
      change K u = L.symm (C u)
      apply L.injective
      rw [hK, zero_smul, sub_zero, L.apply_symm_apply]
    rw [eq]
    exact hC.clm_comp _

#print axioms zeroMass

-- claim: P5-result-5@1
/-- Model for Lemma 2.8. A bounded sequence with uniform squared
approximation error at most M ε² / mass(ε) by compact averages has a
strongly convergent subsequence when the ratio tends to zero. Assumes
the projected convolution estimate and compactness at fixed scale. -/
theorem projectedAverages [CompleteSpace H] (u : ℕ → H) (P : ℕ → H →L[ℝ] H)
    (ε mass : ℕ → ℝ) (B M : ℝ) (hu : ∀ n, ‖u n‖ ≤ B)
    (hP : ∀ k, IsCompactOperator (P k))
    (hr : Tendsto (fun k => ε k ^ 2 / mass k) atTop (𝓝 0))
    (herr : ∀ k n, ‖u n - P k (u n)‖ ^ 2 ≤ M * (ε k ^ 2 / mass k)) :
    ∃ v : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  have ht : TotallyBounded (range u) := by
    rw [Metric.totallyBounded_iff]
    intro r hrpos
    have htend : Tendsto (fun k => M * (ε k ^ 2 / mass k)) atTop (𝓝 0) := by
      simpa using hr.const_mul M
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds
      (show 0 < (r / 2) ^ 2 by positivity))).exists
    obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp
      ((hP k).isCompact_closure_image_closedBall B).totallyBounded (r / 2) (by positivity)
    refine ⟨s, hs, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hp : P k (u n) ∈ closure (P k '' closedBall (0 : H) B) :=
      subset_closure ⟨u n, by simpa using hu n, rfl⟩
    obtain ⟨y, hy, hy'⟩ := Set.mem_iUnion₂.mp (hcover hp)
    apply Set.mem_iUnion₂.mpr
    refine ⟨y, hy, ?_⟩
    rw [Metric.mem_ball] at hy' ⊢
    have he : dist (u n) (P k (u n)) < r / 2 := by
      rw [dist_eq_norm]
      nlinarith [(herr k n).trans_lt hk]
    linarith [dist_triangle (u n) (P k (u n)) y]
  obtain ⟨v, _, h⟩ := (ht.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    (x := u) (fun n => subset_closure (mem_range_self n))
  exact ⟨v, h⟩

#print axioms projectedAverages

end NonLocalLib.Application.P5Compact
