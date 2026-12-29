module
public import NonLocalLib.Kernel.SignedFibers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The intersection with almost every line is at most countable
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

theorem Tangent.finite_lines (h : Tangent J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) (hf : surface k E J < ∞) :
    ∀ᵐ z : Screen e ∂volume, (chord J e z).Finite := by
  obtain ⟨hm,hh⟩ := h.coarea hd he
  have hb : total e J < ∞ := by
    rw [hh,weighted]
    have hu : (∫⁻ x in J, ENNReal.ofReal |⟪N x,e⟫| ∂surface k E) ≤
        ∫⁻ _x in J, ENNReal.ofReal 1 ∂surface k E := by
      apply setLIntegral_mono' h.borel
      intro x hx
      exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [he,h.unit x hx,one_mul]))
    rw [setLIntegral_const,ENNReal.ofReal_one,one_mul] at hu
    exact hu.trans_lt hf
  exact (ae_lt_top' hm hb.ne).mono fun _ hz => Measure.count_apply_lt_top.mp hz

theorem Tangent.countable_lines (h : Tangent J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) : ∀ᵐ z : Screen e ∂volume, (chord J e z).Countable := by
  obtain ⟨C,hm,_,hf,hu⟩ := h.finite_pieces hd
  have hn i := (h.restrict (hu ▸ subset_iUnion C i : C i ⊆ J) (hm i)).finite_lines hd he (hf i)
  filter_upwards [ae_all_iff.mpr hn] with z hz
  rw [← hu,chord,preimage_iUnion]
  exact countable_iUnion fun i => (hz i).countable

theorem Covered.countable_lines (h : Covered k J) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) : ∀ᵐ z : Screen e ∂volume, (chord J e z).Countable := by
  obtain ⟨C,n,hc,_,hs,h0⟩ := h.disjoint
  have ha := same_lines hd he hs h0
  unfold sameLines at ha
  filter_upwards [ha,ae_all_iff.mpr (fun i => (hc i).countable_lines hd he)] with z hz hh
  rw [← hz,chord,preimage_iUnion]
  exact countable_iUnion fun i => hh i

theorem counting_finite {A : Set ℝ} (ha : A.Countable) :
    SigmaFinite (Measure.count.restrict A) := by
  let S : Set (Set ℝ) := insert Aᶜ ((fun x => ({x} : Set ℝ)) '' A)
  refine Measure.sigmaFinite_of_countable (S:=S) ((ha.image _).insert _) ?_ ?_
  · rintro s (rfl|⟨x,_,rfl⟩)
    · rw [Measure.restrict_apply ha.measurableSet.compl,compl_inter_self,measure_empty]
      exact ENNReal.zero_lt_top
    exact (Measure.restrict_le_self _).trans_lt
      (Measure.count_apply_lt_top.mpr (finite_singleton x))
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ A
  · exact mem_sUnion.mpr ⟨{x},Or.inr ⟨x,hx,rfl⟩,rfl⟩
  exact mem_sUnion.mpr ⟨_,Or.inl rfl,hx⟩

#print axioms Tangent.finite_lines
#print axioms Tangent.countable_lines
#print axioms Covered.countable_lines
#print axioms counting_finite

end NonLocalLib.Kernel.Slicing
