module

public import NonLocalLib.Application.P19Recovery
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.Positivity

/-!
# Compactness of bounded vector displacements by averaging translations
-/

public section

open Set MeasureTheory Filter Topology Metric

namespace NonLocalLib.Application.P19

open NonLocalLib.Application.P19Recovery (bounded bounded_closed)

variable {d : ℕ} {D : Set (Space d)} {R : ℝ}

/-- Compactness of each fixed averaging operator can be established
independently of the small-scale squared translation estimate. -/
theorem averaging_compact {u : ℕ → Field D}
    (hu : Bornology.IsBounded (range u))
    (A : ℕ → Field D →ₗ[ℝ] Field D) (ha : ∀ k, IsCompactOperator (A k))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ k, ∀ᶠ n in atTop, ‖u n - A k (u n)‖ ^ 2 ≤ b k) :
    IsCompact (closure (range u)) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨k, hk⟩ := (hb.eventually (gt_mem_nhds (sq_pos_of_pos hhalf))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he k)
  obtain ⟨K, hK, hsub⟩ := (ha k).image_subset_compact_of_bounded hu
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) hhalf
  refine ⟨s ∪ u '' Iio N, hs.union ((finite_Iio N).image u), ?_⟩
  rintro _ ⟨n, rfl⟩
  simp only [mem_iUnion]
  rcases lt_or_ge n N with h | h
  · exact ⟨u n, Or.inr ⟨n, h, rfl⟩, mem_ball_self hε⟩
  have hmem := hcover (hsub (show A k (u n) ∈ A k '' range u from
    ⟨u n, mem_range_self _, rfl⟩))
  simp only [mem_iUnion, mem_ball] at hmem
  obtain ⟨y, hy, hdist⟩ := hmem
  refine ⟨y, Or.inl hy, ?_⟩
  have hnear : dist (u n) (A k (u n)) < ε/2 := by
    rw [dist_eq_norm]
    by_contra! hbad
    exact (not_lt_of_ge ((pow_le_pow_left₀ hhalf.le hbad 2).trans (hN n h))) hk
  exact (dist_triangle _ (A k (u n)) _).trans_lt
    ((add_lt_add hnear hdist).trans_eq (add_halves _))

-- claim: P19-t6-2@1
/-- Theorem 6.2, (6.12)–(6.13), using the squared translation bound
(6.28) after restriction to the chosen horizon subsequence. Jensen's
inequality controls approximation by averaging in vector L². Finite
covers of the smoothed tails and the finite initial segment give a
strongly convergent subsequence satisfying the boundary constraint and
essential bound. Inputs include L² boundedness, compact linear averages
at each fixed scale, their representation by the translated fields
and the vanishing uniform translation estimate. No construction of the
convolution operators or proof of (6.26) is included. -/
theorem spatialCompact {S : Set (Field D)} (hS : IsClosed S)
    {u : ℕ → Field D} (hr : ∀ n, u n ∈ bounded S R)
    (hu : Bornology.IsBounded (range u))
    (A : ℕ → Field D →ₗ[ℝ] Field D) (ha : ∀ k, IsCompactOperator (A k))
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (shift : ℕ → ℕ → Space d → Field D)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ k, ∀ᶠ n in atTop,
      Integrable (shift k n) ν ∧ A k (u n) = ∫ ξ, shift k n ξ ∂ν ∧
      Integrable (fun ξ => ‖u n - shift k n ξ‖ ^ 2) ν ∧
      (∫ ξ, ‖u n - shift k n ξ‖ ^ 2 ∂ν) ≤ b k) :
    ∃ v ∈ bounded S R, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  have hc : IsCompact (closure (range u)) := by
    apply averaging_compact hu A ha hb
    intro k
    filter_upwards [he k] with n hn
    obtain ⟨hi, hav, hs, hbound⟩ := hn
    have heq : u n - A k (u n) = ∫ ξ, u n - shift k n ξ ∂ν := by
      rw [integral_sub (integrable_const _) hi, hav]
      simp
    rw [heq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      (le_trans ?_ hbound)
    exact (convexOn_pow 2).map_integral_le (continuousOn_pow 2) isClosed_Ici
      (Eventually.of_forall fun _ => norm_nonneg _) ((integrable_const _).sub hi).norm hs
  obtain ⟨v, _, φ, hφ, hv⟩ := hc.tendsto_subseq (x := u)
    (fun n => subset_closure (mem_range_self n))
  exact ⟨v, (bounded_closed hS R).mem_of_tendsto hv (Eventually.of_forall fun n => hr (φ n)),
    φ, hφ, hv⟩

#print axioms spatialCompact

end NonLocalLib.Application.P19
