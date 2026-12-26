module

public import NonLocalLib.Application.E5PhysicalRepresentatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Equivalence of the physical and transformed boundary tests

The input class uses the continuous L¹ representative from E5,
positive finite slab bounds on the physical gradient and only the
compact separated tests of (2.2). The converse uses orthogonal
projection to choose a measurable physical field at exceptional times.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Physical
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


open E6Continue.Distribution

def Equations (m : ℝ) (U : ℝ≥0 → State E) (W : ℝ → Dir E) :=
    (∀ᵐ t : ℝ, 0 < t → HasTrace (W t) (pressure m ∘ ⇑(U t.toNNReal))) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → MemLp W 2 (volume.restrict (Ioc a b)) ∧
      ∀ η, TimeTest a b η → ∀ p : Height, ∀ u : tests E,
        p.val 0 * (∫ t in Ioc a b, lin volume u.val (U t.toNNReal) * deriv η t) =
          ∫ t in Ioc a b, ⟪field p u,W t⟫ * η t

/-- Half-space Dirichlet-energy formulation. All spatial inputs and
tests are in physical variables. The chosen boundary representative
is continuous into L¹. -/
structure Weak (m : ℝ) (f : State E) (U : ℝ≥0 → State E) : Prop where
  initial : U 0 = f
  time : Continuous U
  extension : ∃ W : ℝ → Dir E, Equations m U W

theorem Weak.boundary (h : Weak m f U) : Boundary m f U := by
  obtain ⟨W,ht,hi⟩ := h.extension
  refine ⟨h.initial,h.time,trace E ∘ W,residual E ∘ W,
    ht.mono (fun t h ht => ⟨values_in _,(h ht).represents⟩),?_⟩
  intro a b ha hb
  obtain ⟨hm,he⟩ := hi a b ha hb
  refine ⟨hm.continuousLinearMap_comp _,hm.continuousLinearMap_comp _,?_⟩
  intro η hη p u
  simp only [he η hη p u,field_pair,Function.comp_apply]

variable (E)

def restore : Ambient E →L[ℝ] Dir E :=
  (coordinates E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Chart E).orthogonalProjectionOnto.comp (forget E).symm.toContinuousLinearMap)

variable {E}

theorem restored {z : Ambient E} (hz : z ∈ upper E) :
    (trace E (restore E z),residual E (restore E z)) = z := by
  change forget E (coordinates E ((coordinates E).symm
    ((Chart E).orthogonalProjectionOnto ((forget E).symm z)))).val = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  have he := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨_,image_superset hz⟩ : Chart E)
  change (Chart E).orthogonalProjectionOnto ((forget E).symm z) = _ at he
  rw [he]
  exact (forget E).apply_symm_apply z

theorem weak_of_boundary (h : Boundary m f U) : Weak m f U := by
  obtain ⟨G,H,ht,hi⟩ := h.energy
  let W := fun t => restore E (G t,H t)
  have he : ∀ᵐ t : ℝ, 0 < t → trace E (W t) = G t ∧ residual E (W t) = H t := by
    filter_upwards [ht] with t h h'
    exact Prod.mk.inj (restored (h h').1)
  refine ⟨h.initial,h.time,W,?_,?_⟩
  · filter_upwards [he,ht] with t he ht hp
    rw [hasTrace_iff,(he hp).1]
    exact (ht hp).2
  intro a b ha hb
  obtain ⟨hg,hh,hq⟩ := hi a b ha hb
  constructor
  · have h₁ := hg.continuousLinearMap_comp (ContinuousLinearMap.inl ℝ (Sobolev E oneOrder)
       (Modes E))
    have h₂ := hh.continuousLinearMap_comp (ContinuousLinearMap.inr ℝ (Sobolev E oneOrder)
       (Modes E))
    have hz : MemLp (fun t => (G t,H t)) 2 (volume.restrict (Ioc a b)) := by
      simpa only [Pi.add_def,Function.comp_def,ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using h₁.add h₂
    exact hz.continuousLinearMap_comp _
  intro η hη p u
  rw [hq η hη p u]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioc] with t h h'
  have ht := h (ha.trans h'.1)
  rw [field_pair,ht.1,ht.2]

theorem weak_iff : Weak m f U ↔ Boundary m f U := ⟨Weak.boundary,weak_of_boundary⟩

#print axioms weak_iff

end NonLocalLib.Application.E5Physical
