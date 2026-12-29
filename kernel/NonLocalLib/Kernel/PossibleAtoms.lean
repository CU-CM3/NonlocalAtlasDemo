module
public import NonLocalLib.Kernel.ProfileToFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite list of possible atoms may contain zero coefficients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {a b : ℝ}

/-- Discard zero coefficients before forming the one-dimensional derivative.
This permits projections tangent to the displacement jump. -/
theorem SpecialLine.active_derivative (h : SpecialLine U S w f g)
    (hs : S.Finite) (hf : MemLp f 2 MeasureTheory.volume) :
    ∃ R : Derivative U w, (↑R.J : Set ℝ) ⊆ S ∧ ⇑R.g =ᵐ[MeasureTheory.volume] f := by
  classical
  let T := hs.toFinset.filter (fun t => g t ≠ 0)
  have ht : ∀ t ∈ T, t ∈ S ∧ g t ≠ 0 := by
    intro t
    simp only [T,Finset.mem_filter,hs.mem_toFinset]
    exact id
  refine ⟨⟨hf.toLp f,T,g,?_,?_⟩,fun t h' => (ht t h').1,hf.coeFn_toLp⟩
  · intro t ht'
    exact ⟨h.inside (ht t ht').1,(ht t ht').2⟩
  intro q
  have he : (∑ t ∈ T, g t * q.φ t) = ∑ t ∈ hs.toFinset, g t * q.φ t := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro t h' hx
    have hz : g t = 0 := by
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨h',hne⟩)
    rw [hz,zero_mul]
  rw [h.parts,neg_neg,he,← finite_count_sum hs.toFinset (fun t => g t * q.φ t),hs.coe_toFinset]
  congr 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht' => by rw [q.zero ht',mul_zero])]
  exact integral_congr_ae (hf.coeFn_toLp.symm.mono fun t ht' => congrArg (· * q.φ t) ht')

theorem SpecialLine.possible_cost (h : SpecialLine U S w f g)
    (hs : S.Finite) (hf : MemLp f 2 MeasureTheory.volume)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    FiniteSBV U w ∧ griffith U a b w ≤
      ENNReal.ofReal a * (∫⁻ t, ENNReal.ofReal (f t ^ 2)) +
      ENNReal.ofReal b * Measure.count S := by
  obtain ⟨R,hj,hg⟩ := h.active_derivative hs hf
  refine ⟨⟨h.integrable,R,(h.volume.congr hg.symm).integrableOn⟩,?_⟩
  have hi : Integrable (fun x => f x ^ 2) MeasureTheory.volume :=
    (memLp_two_iff_integrable_sq h.volume.aestronglyMeasurable).mp hf
  have he : (∫ t in U, (R.g t)^2) = ∫ t, (f t)^2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun t => f t ^ 2)
      (fun t ht => by simp [h.supported t ht])]
    exact integral_congr_ae (hg.restrict.mono fun t ht => congrArg (· ^ 2) ht)
  rw [R.griffith_eq h.domain,he,ENNReal.ofReal_add
    (mul_nonneg ha (integral_nonneg fun _ => sq_nonneg _)) (mul_nonneg hb (by positivity)),
    ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb,ENNReal.ofReal_natCast,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _),
    ← Measure.count_apply_finset]
  exact add_le_add le_rfl (mul_le_mul_right (measure_mono hj) _)

#print axioms SpecialLine.active_derivative
#print axioms SpecialLine.possible_cost

end NonLocalLib.Kernel.Slicing
