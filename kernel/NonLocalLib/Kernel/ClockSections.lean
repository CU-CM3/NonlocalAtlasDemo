module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Probability bound outside exceptional clock paths

An event in a product experiment has probability at most the
exceptional probability plus a uniform bound on the other sections.
The event to be estimated only needs a measurable cover.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.ProductBound

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : Set W} {F S : Set (Ω × W)} {δ : ℝ}

theorem sections (hd : MeasurableSet D) (hf : MeasurableSet F) (hs : S ⊆ F)
    (hp : 0 ≤ δ) (h : ∀ w ∉ D, P.real ((fun ω => (ω,w)) ⁻¹' F) ≤ δ) :
    (P.prod Q).real S ≤ Q.real D + δ := by
  let G := F ∩ Prod.snd ⁻¹' Dᶜ
  have hm : MeasurableSet G := hf.inter (measurable_snd hd.compl)
  have hu : S ⊆ univ ×ˢ D ∪ G := by
    intro p hv
    by_cases he : p.2 ∈ D
    · exact Or.inl ⟨trivial,he⟩
    exact Or.inr ⟨hs hv,he⟩
  refine (measureReal_mono hu).trans ((measureReal_union_le _ _).trans ?_)
  have hb : (P.prod Q) G ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply_symm hm]
    apply (lintegral_mono (g := fun _ => ENNReal.ofReal δ) ?_).trans (by simp)
    intro w
    by_cases he : w ∈ D
    · have hh : (fun ω => (ω,w)) ⁻¹' G = ∅ :=
        eq_empty_of_forall_notMem fun _ hw => hw.2 he
      simp [hh]
    exact (measure_mono (preimage_mono (show G ⊆ F from inter_subset_left))).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp).mpr (h w he))
  simp only [measureReal_def,Measure.prod_prod,measure_univ,one_mul]
  exact add_le_add le_rfl ((ENNReal.toReal_mono (by finiteness) hb).trans_eq
    (ENNReal.toReal_ofReal hp))

#print axioms sections

end NonLocalLib.Kernel.ProductBound
