module
public import NonLocalLib.Kernel.TangentShadow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing lines that meet the critical set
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

omit [FiniteDimensional ℝ E] in
theorem Tangent.measurable_normal (h : Tangent J N) : Measurable (J.indicator N) := by
  classical
  exact h.cont.measurable_piecewise continuousOn_const h.borel

def criticalSet (J : Set E) (N : E → E) (e : E) : Set E :=
  {x ∈ J | ⟪N x,e⟫ = 0}

omit [FiniteDimensional ℝ E] in
theorem Tangent.critical_borel (h : Tangent J N) (e : E) :
    MeasurableSet (criticalSet J N e) := by
  have ht : criticalSet J N e = J ∩ {x | ⟪J.indicator N x,e⟫ = 0} := by
    ext x
    by_cases hx : x ∈ J <;> simp [criticalSet,hx]
  rw [ht]
  exact h.borel.inter (measurableSet_eq_fun
    ((show Continuous (fun y : E => ⟪y,e⟫) by fun_prop).measurable.comp h.measurable_normal) measurable_const)

omit [FiniteDimensional ℝ E] in
theorem Tangent.drop_weight (h : Tangent J N) (e : E) (k : ℕ) :
    weighted k e N (J \ criticalSet J N e) = weighted k e N J := by
  have hs : criticalSet J N e ⊆ J := fun _ hx => hx.1
  have hm := h.critical_borel e
  have hz : weighted k e N (criticalSet J N e) = 0 := by
    unfold weighted
    apply (lintegral_congr_ae _).trans lintegral_zero
    filter_upwards [ae_restrict_mem hm] with x hx
    simp [hx.2]
  have hsplit : weighted k e N J = weighted k e N (J \ criticalSet J N e)
      + weighted k e N (criticalSet J N e) := by
    unfold weighted
    exact (congrArg (fun T => weighted k e N T) (sdiff_union_of_subset hs).symm).trans
      (lintegral_union hm disjoint_sdiff_left)
  rw [hz,add_zero] at hsplit
  exact hsplit.symm

theorem drop_shadow (hh : volume (screenMap e '' T) = 0) (J : Set E) :
    encounters e J =ᵐ[volume] encounters e (J \ T) := by
  have ha : ∀ᵐ z : Screen e ∂volume, z ∉ screenMap e '' T := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using hh
  filter_upwards [ha] with z hz
  rw [encounters,encounters,chord,chord,preimage_sdiff,
    show point e z ⁻¹' T = ∅ from empty_chord hz,sdiff_empty]

theorem Tangent.coarea (h : Tangent J N) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    AEMeasurable (encounters e J) volume ∧ total e J = weighted k e N J := by
  have hm := h.critical_borel e
  have ht := (h.restrict (show criticalSet J N e ⊆ J from fun _ hx => hx.1) hm).critical
    hd he (fun _ hx => hx.2)
  have ha := drop_shadow ht J
  obtain ⟨hb,hw⟩ := (h.restrict sdiff_subset (h.borel.diff hm)).transverse hd he
    (fun _ hx h0 => hx.2 ⟨hx.1,h0⟩)
  exact ⟨hb.aemeasurable.congr ha.symm,(lintegral_congr_ae ha).trans
    (hw.trans (h.drop_weight e k))⟩

#print axioms Tangent.measurable_normal
#print axioms Tangent.critical_borel
#print axioms Tangent.drop_weight
#print axioms drop_shadow
#print axioms Tangent.coarea

end NonLocalLib.Kernel.Slicing
