module

public import NonlocalKernel.Optimality
public import NonlocalKernel.Variational
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# I8 · Antil, Khatri and Warma (2019)

For Dirichlet controls, the adjoint of the state map involves the negative
exterior normal derivative. Robin controls instead use the exterior value in
the weighted observation space.
-/

public section

namespace Applications.I8

open NonlocalKernel.Optimality NonlocalKernel.Variational
open scoped RealInnerProductSpace

variable {E H Z : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

-- claim: I8-result-2@1
/-- Theorem 3.5, (3.4), printed p. 9. Use transposition to construct the
unique interior state and bound its norm from the load and exterior data.
The test operator L must be a bounded isomorphism and the exterior normal
map N must be bounded into the whole exterior L² space. This last input,
especially near the boundary for s ≥ 1/2, is not established here. -/
theorem transposition [NormedSpace ℝ E] [CompleteSpace H]
    (L : E ≃L[ℝ] H) (N : E →L[ℝ] Z) (f : StrongDual ℝ E) (z : Z) :
    (∃! u : H, ∀ v, ⟪u, L v⟫ = f v - ⟪z, N v⟫) ∧
    ∀ u : H, (∀ v, ⟪u, L v⟫ = f v - ⟪z, N v⟫) →
      ‖u‖ ≤ (‖f‖ + ‖z‖ * ‖N‖) * ‖L.symm.toContinuousLinearMap‖ := by
  let g := (f - (innerSL ℝ z).comp N).comp L.symm.toContinuousLinearMap
  let u := (InnerProductSpace.toDual ℝ H).symm g
  have weak (v : E) : ⟪u, L v⟫ = f v - ⟪z, N v⟫ := by
    unfold u
    rw [InnerProductSpace.toDual_symm_apply]
    change f (L.symm (L v)) - ⟪z, N (L.symm (L v))⟫ = _
    rw [L.symm_apply_apply]
  have unique (w : H) (hw : ∀ v, ⟪w, L v⟫ = f v - ⟪z, N v⟫) : w = u := by
    apply ext_inner_right ℝ
    intro x
    obtain ⟨v, rfl⟩ := L.surjective x
    rw [hw, weak]
  refine ⟨⟨u, weak, unique⟩, ?_⟩
  intro w hw
  rw [unique w hw]
  have ext : ‖(innerSL ℝ z).comp N‖ ≤ ‖z‖ * ‖N‖ := by
    simpa only [innerSL_apply_norm] using (innerSL ℝ z).opNorm_comp_le N
  calc
    ‖u‖ = ‖g‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map _
    _ ≤ ‖f - (innerSL ℝ z).comp N‖ * ‖L.symm.toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add_right ext _)) (norm_nonneg _)

#print axioms transposition

-- claim: I8-result-3@1
/-- Theorem 4.1, printed p. 14. Minimize over a weakly compact ball by
Riesz representation and Banach–Alaoglu. Bounded admissible controls or a
positive penalty with nonnegative state cost suffice. Convexity and a
positive penalty give uniqueness. Lower semicontinuity of the reduced
state cost in weak coordinates is an input, as is the bounded state map. -/
theorem reducedMinimum [CompleteSpace Z] (S : Z →L[ℝ] H) (J : H → ℝ)
    {K : Set Z} (ne : K.Nonempty) (closed : IsClosed K) (cv : Convex ℝ K)
    (lsc : LowerSemicontinuous (fun w : WeakDual ℝ Z =>
      J (S ((InnerProductSpace.toDual ℝ Z).symm w.toStrongDual))))
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (size : (∃ R, ∀ z ∈ K, ‖z‖ ≤ R) ∨ (0 < ξ ∧ ∀ x, 0 ≤ J x)) :
    let F := fun z => J (S z) + ξ / 2 * ‖z‖ ^ 2
    (∃ z ∈ K, IsMinOn F K z) ∧
    (0 < ξ → ConvexOn ℝ Set.univ J → ∃! z, z ∈ K ∧ IsMinOn F K z) := by
  intro F
  let e := fun w : WeakDual ℝ Z => (InnerProductSpace.toDual ℝ Z).symm w.toStrongDual
  have onto : Function.Surjective e := by
    intro z
    refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Z z), ?_⟩
    exact (InnerProductSpace.toDual ℝ Z).symm_apply_apply z
  have norm (w : WeakDual ℝ Z) : ‖e w‖ = ‖w.toStrongDual‖ :=
    (InnerProductSpace.toDual ℝ Z).symm.norm_map _
  have pair (w : WeakDual ℝ Z) (y : Z) : ⟪y, e w⟫ = w y := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have weakClosed : IsClosed (e ⁻¹' K) := by
    rw [← closure_subset_iff_isClosed]
    intro v hv
    obtain ⟨p, hp, proj⟩ := exists_norm_eq_iInf_of_complete_convex ne closed.isComplete cv (e v)
    let D := {w : WeakDual ℝ Z | w (e v - p) ≤ ⟪e v - p, p⟫}
    have hd : IsClosed D := isClosed_le (WeakDual.continuous_eval continuous_id _) continuous_const
    have incl : e ⁻¹' K ⊆ D := by
      intro w hw
      have step := (norm_eq_iInf_iff_real_inner_le_zero cv hp).mp proj (e w) hw
      rw [inner_sub_right, pair, sub_nonpos] at step
      exact step
    have eq : ‖e v - p‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, pair, sub_nonpos]
      exact closure_minimal incl hd hv
    have same := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm eq (sq_nonneg _))))
    exact (show e v ∈ K by rw [same]; exact hp)
  have penalty : LowerSemicontinuous (fun w => ξ / 2 * ‖e w‖ ^ 2) := by
    rcases hξ.eq_or_lt with h | h
    · rw [← h]
      simp only [zero_div, zero_mul]
      exact continuous_const.lowerSemicontinuous
    have pos : 0 < ξ / 2 := half_pos h
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro b
    by_cases hb : b < 0
    · have empty : (fun w => ξ / 2 * ‖e w‖ ^ 2) ⁻¹' Set.Iic b = ∅ := by
        ext w
        exact iff_false_intro (not_le.mpr (hb.trans_le (mul_nonneg pos.le (sq_nonneg _))))
      rw [empty]
      exact isClosed_empty
    have ball : (fun w => ξ / 2 * ‖e w‖ ^ 2) ⁻¹' Set.Iic b =
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Z) (Real.sqrt (b / (ξ / 2))) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Metric.mem_closedBall, dist_zero_right]
      rw [norm, Real.le_sqrt (norm_nonneg _) (div_nonneg (not_lt.mp hb) pos.le),
        le_div_iff₀ pos, mul_comm]
    rw [ball]
    exact WeakDual.isClosed_closedBall _ _
  have lower : LowerSemicontinuous (fun w => F (e w)) := lsc.add penalty
  obtain ⟨y, hy⟩ := ne
  obtain ⟨R, bound⟩ : ∃ R, ∀ z ∈ K, F z ≤ F y → ‖z‖ ≤ R := by
    rcases size with ⟨R, hR⟩ | ⟨pos, nonnegative⟩
    · exact ⟨R, fun z hz _ => hR z hz⟩
    · refine ⟨Real.sqrt (F y / (ξ / 2)), fun z _ hz => Real.le_sqrt_of_sq_le ?_⟩
      rw [le_div_iff₀ (half_pos pos), mul_comm]
      exact (le_add_of_nonneg_left (nonnegative (S z))).trans hz
  let T := (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Z) R) ∩ (e ⁻¹' K)
  have compact : IsCompact T := (WeakDual.isCompact_closedBall _ R).inter_right weakClosed
  have lift (z : Z) (hz : z ∈ K) (small : F z ≤ F y) : ∃ w ∈ T, e w = z := by
    obtain ⟨w, rfl⟩ := onto z
    refine ⟨w, ⟨?_, hz⟩, rfl⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ← norm]
    exact bound _ hz small
  obtain ⟨w₀, hw₀, _⟩ := lift y hy le_rfl
  obtain ⟨w, hw, optimal⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨w₀, hw₀⟩ compact (lower.lowerSemicontinuousOn T)
  have compare (z : Z) (hz : z ∈ K) (small : F z ≤ F y) : F (e w) ≤ F z := by
    obtain ⟨x, hx, rfl⟩ := lift z hz small
    exact optimal hx
  have minimum : IsMinOn F K (e w) := by
    intro z hz
    rcases le_total (F z) (F y) with small | large
    · exact compare z hz small
    · exact (compare y hy le_rfl).trans large
  refine ⟨⟨e w, hw.2, minimum⟩, ?_⟩
  intro pos convex
  refine ⟨e w, ⟨hw.2, minimum⟩, ?_⟩
  rintro z ⟨hz, hzmin⟩
  by_contra diff
  let v := e w
  have hv : v ∈ K := hw.2
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have midpoint := cv hz hv hhalf hhalf sum
  have j := convex.2 (Set.mem_univ (S z)) (Set.mem_univ (S v)) hhalf hhalf sum
  change J ((1 / 2 : ℝ) • S z + (1 / 2 : ℝ) • S v) ≤ 1 / 2 * J (S z) + 1 / 2 * J (S v) at j
  rw [← map_smul, ← map_smul, ← map_add] at j
  have square : ‖(1 / 2 : ℝ) • z + (1 / 2 : ℝ) • v‖ ^ 2 =
      (‖z‖ ^ 2 + ‖v‖ ^ 2) / 2 - ‖z - v‖ ^ 2 / 4 := by
    rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hhalf, mul_pow, norm_add_sq_real,
      norm_sub_sq_real]
    ring
  have gap := mul_pos pos (sq_pos_of_pos (norm_pos_iff.mpr (show z - v ≠ 0 from
    sub_ne_zero.mpr diff)))
  have h₁ : F z ≤ F ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • v) := hzmin midpoint
  have h₂ : F v ≤ F ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • v) := minimum midpoint
  unfold F at h₁ h₂
  rw [square] at h₁ h₂
  linarith only [j, gap, h₁, h₂]

#print axioms reducedMinimum

-- claim: I8-result-4@1
/-- Lemma 4.2 and Theorem 4.3, (4.3)–(4.6), printed pp. 15–16. Test the
very weak equation with the adjoint and differentiate the reduced cost.
The Dirichlet projection uses the positive normal derivative divided by ξ.
The concrete very weak identity, adjoint regularity and normal map are inputs. -/
theorem dirichletProjection [NormedSpace ℝ E] [CompleteSpace H]
    (L : E ≃L[ℝ] H) (N : E →L[ℝ] Z) (S : Z →L[ℝ] H)
    (state : ∀ w v, ⟪S w, L v⟫ = -⟪w, N v⟫)
    {K : Set Z} (cv : Convex ℝ K) {z : Z} (hz : z ∈ K) {ξ : ℝ} (hξ : 0 < ξ)
    (J : H → ℝ) (D : StrongDual ℝ H) (deriv : HasFDerivAt J D (S z))
    (minimum : IsMinOn (fun w => J (S w) + ξ / 2 * ‖w‖ ^ 2) K z) :
    let p := L.symm ((InnerProductSpace.toDual ℝ H).symm D)
    (∀ w, D (S w) = -⟪N p, w⟫) ∧
    ‖ξ⁻¹ • N p - z‖ = ⨅ w : K, ‖ξ⁻¹ • N p - (w : Z)‖ := by
  let p := L.symm ((InnerProductSpace.toDual ℝ H).symm D)
  have pairing (w : Z) : D (S w) = -⟪N p, w⟫ := by
    have h := state w p
    rw [show L p = _ from L.apply_symm_apply _, real_inner_comm _ (S w),
      InnerProductSpace.toDual_symm_apply, real_inner_comm (N p) w] at h
    exact h
  refine ⟨pairing, ?_⟩
  have adj (w : Z) : D (S w) = ⟪-N p, w⟫ := by rw [pairing, inner_neg_left]
  simpa only [neg_smul, smul_neg, neg_neg] using
    projection_of_minimum cv hz hξ S J D (-N p) deriv adj minimum

#print axioms dirichletProjection

-- claim: I8-result-5@1
/-- Lemma 5.2 and Theorem 5.3, (5.3)–(5.6), printed pp. 18–19. Construct
the state and adjoint in the energy space E. Symmetry yields the exterior
adjoint value R p in the weighted control space Z, hence projection of
-R p / ξ. The concrete Robin form, traces and weighted realization are inputs. -/
theorem robinProjection [InnerProductSpace ℝ E] [CompleteSpace E]
    (I : E →L[ℝ] H) (R : E →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : IsCoercive B) (symm : ∀ u v, B u v = B v u)
    {K : Set Z} (cv : Convex ℝ K) {z : Z} (hz : z ∈ K) {ξ : ℝ} (hξ : 0 < ξ)
    (J : H → ℝ) (D : StrongDual ℝ H) :
    let U := (solve B hB).comp (pivotLoad R)
    let S := I.comp U
    let p := solve B hB (D.comp I)
    HasFDerivAt J D (S z) →
    IsMinOn (fun w => J (S w) + ξ / 2 * ‖w‖ ^ 2) K z →
    (∀ v, B p v = D (I v)) ∧ (∀ w, D (S w) = ⟪R p, w⟫) ∧
    ‖(-ξ⁻¹) • R p - z‖ = ⨅ w : K, ‖(-ξ⁻¹) • R p - (w : Z)‖ := by
  intro U S p deriv minimum
  have weak (v : E) : B p v = D (I v) := solve_apply B hB (D.comp I) v
  have adj (w : Z) : D (S w) = ⟪R p, w⟫ := by
    calc
      _ = B p (U w) := (weak (U w)).symm
      _ = B (U w) p := symm p _
      _ = ⟪w, R p⟫ := pivotSolution_apply R B hB w p
      _ = _ := real_inner_comm _ _
  exact ⟨weak, adj, projection_of_minimum cv hz hξ S J D (R p) deriv adj minimum⟩

#print axioms robinProjection

end Applications.I8
