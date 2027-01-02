module

public import NonLocalLib.Application.P4Green
public import NonLocalLib.Application.P4Localization

/-!
# P4 — weak and almost-everywhere equilibrium on measurable subregions

Test the whole body first. Splitting the work then allows localization on
either part, without pointwise choices for the trace of an L² class.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

variable {I : Set V} {b g : V → V}

theorem testable.smaller {D : Set V} (v : Fields s) (h : D ⊆ s) (hf : testable s b v) :
    testable D b v :=
  Integrable.mono_measure hf (Measure.restrict_mono_set _ h)

/-- The Dirichlet equation determines the body force. The reaction on
the volume constraint is free. -/
theorem displacement_iff (H : Coefficients s w κ η) (hs : s.Nonempty)
    (hi : I ⊆ s) (hm : MeasurableSet I) (u : Fields s)
    (hb : ∀ v : Fields s, fixedOn I v → testable (s \ I) b v) :
    (∀ v : Fields s, fixedOn I v → work18 w κ η u v = loadOn (s \ I) b v) ↔
      negativeL s w κ η u =ᵐ[dom (s \ I)] b := by
  have := H.rows.finite
  let f := negativeL s w κ η u
  have body (v : Fields s) (hv : fixedOn I v) :
      work18 w κ η u v = loadOn (s \ I) f v := by
    obtain ⟨ht,he⟩ := green_identity H hs u v
    rw [← he,split_work hi hm ht,load_zero _ hv,add_zero]
  constructor
  · intro he
    apply detected sdiff_subset hi (H.rows.opened.measurableSet.diff hm) hm
      disjoint_sdiff_left
    intro v hv
    exact ⟨testable.smaller v sdiff_subset (green_identity H hs u v).1,hb v hv,
      (body v hv).symm.trans (he v hv)⟩
  intro he v hv
  exact (body v hv).trans (load_congr v he)

/-- With traction prescribed, localization recovers *both* equations. -/
theorem traction_iff (H : Coefficients s w κ η) (hs : s.Nonempty)
    (d : FreeData s I b g) (hm : MeasurableSet I) (u : Fields s) :
    (∀ v, work18 w κ η u v = freeLoad I b g v) ↔
      negativeL s w κ η u =ᵐ[dom (s \ I)] b ∧ negativeL s w κ η u =ᵐ[dom I] g := by
  have := H.rows.finite
  constructor
  · intro he
    constructor
    · apply (displacement_iff H hs d.subset hm u (fun v _ => d.body v)).mp
      intro v hv
      rw [he,freeLoad,load_zero g hv,add_zero]
    apply detected d.subset sdiff_subset hm (H.rows.opened.measurableSet.diff hm)
      disjoint_sdiff_right
    intro v hv
    obtain ⟨ht,hw⟩ := green_identity H hs u v
    refine ⟨testable.smaller v d.subset ht,d.boundary v,?_⟩
    rw [split_work d.subset hm ht,load_zero _ hv,zero_add,he,freeLoad,load_zero b hv,
      zero_add] at hw
    exact hw
  rintro ⟨hb,hg⟩ v
  obtain ⟨ht,hw⟩ := green_identity H hs u v
  rw [← hw,split_work d.subset hm ht,load_congr v hb,load_congr v hg,freeLoad]

#print axioms displacement_iff
#print axioms traction_iff

end NonLocalLib.Application.P4.Body
