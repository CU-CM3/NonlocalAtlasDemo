module
public import NonLocalLib.Kernel.OpenLineParts
public import NonLocalLib.Kernel.FiniteProfile
public import NonLocalLib.Kernel.SliceGriffith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A profile with square integrable density and finite nonzero atoms has the finite fracture representation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {a b : ℝ}

theorem SpecialLine.finite_derivative (h : SpecialLine U S w f g)
    (hs : S.Finite) (hn : ∀ t ∈ S, g t ≠ 0) (hf : MemLp f 2 MeasureTheory.volume) :
    ∃ R : Derivative U w, R.J = hs.toFinset ∧ ⇑R.g =ᵐ[MeasureTheory.volume] f := by
  classical
  refine ⟨⟨hf.toLp f,hs.toFinset,g,?_,?_⟩,rfl,hf.coeFn_toLp⟩
  · intro t ht
    exact ⟨h.inside (hs.mem_toFinset.mp ht),hn t (hs.mem_toFinset.mp ht)⟩
  intro q
  rw [h.parts,neg_neg,← finite_count_sum hs.toFinset (fun t => g t * q.φ t),hs.coe_toFinset]
  congr 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [q.zero ht,mul_zero])]
  exact integral_congr_ae (hf.coeFn_toLp.symm.mono fun t ht => congrArg (· * q.φ t) ht)

theorem SpecialLine.finite_cost (h : SpecialLine U S w f g)
    (hs : S.Finite) (hn : ∀ t ∈ S, g t ≠ 0) (hf : MemLp f 2 MeasureTheory.volume)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    FiniteSBV U w ∧ griffith U a b w ≤
      ENNReal.ofReal a * (∫⁻ t, ENNReal.ofReal (f t ^ 2)) +
      ENNReal.ofReal b * Measure.count S := by
  obtain ⟨R,hj,hg⟩ := h.finite_derivative hs hn hf
  refine ⟨⟨h.integrable,R,(h.volume.congr hg.symm).integrableOn⟩,?_⟩
  have hi : Integrable (fun x => f x ^ 2) MeasureTheory.volume :=
    (memLp_two_iff_integrable_sq h.volume.aestronglyMeasurable).mp hf
  have he : (∫ t in U, (R.g t)^2) = ∫ t, (f t)^2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun t => f t ^ 2)
      (fun t ht => by simp [h.supported t ht])]
    exact integral_congr_ae (hg.restrict.mono fun t ht => congrArg (· ^ 2) ht)
  rw [R.griffith_eq h.domain,he,hj,ENNReal.ofReal_add
    (mul_nonneg ha (integral_nonneg fun _ => sq_nonneg _)) (mul_nonneg hb (by positivity)),
    ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb,ENNReal.ofReal_natCast,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _)]
  rw [← Measure.count_apply_finset,hs.coe_toFinset]

#print axioms SpecialLine.finite_derivative
#print axioms SpecialLine.finite_cost

end NonLocalLib.Kernel.Slicing
