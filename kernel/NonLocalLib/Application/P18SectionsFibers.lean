module

public import NonLocalLib.Application.P18SectionsContent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hausdorff length of moving sections of a compact spacetime set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

def fiber (S : Set (ℝ × Plane)) (t : ℝ) := {x : Plane | (t,x) ∈ S}

theorem covered {S : Set (ℝ × Plane)} (hs : IsCompact S) {U : Set Plane} (hu : IsOpen U) :
    IsOpen {t | fiber S t ⊆ U} := by
  have he : {t | fiber S t ⊆ U} = (Prod.fst '' (S ∩ (Prod.snd ⁻¹' Uᶜ)))ᶜ := by
    ext t
    constructor
    · rintro (h : fiber S t ⊆ U) ⟨⟨s,x⟩,⟨hx,hy⟩,rfl⟩
      exact hy (h (show x ∈ fiber S s from hx))
    intro h x hx
    by_contra hn
    exact h ⟨(t,x),⟨hx,hn⟩,rfl⟩
  rw [he]
  exact ((hs.inter_right (hu.isClosed_compl.preimage continuous_snd)).image
    continuous_fst).isClosed.isOpen_compl

theorem compact_cost {S : Set (ℝ × Plane)} (hs : IsCompact S) (r : ℝ≥0∞) :
    UpperSemicontinuous fun t => cost r (fiber S t) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro a
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  change cost r (fiber S t) < a at ht
  simp only [cost,iInf_lt_iff] at ht
  obtain ⟨U,hc,ho,hd,hh⟩ := ht
  filter_upwards [(covered hs (isOpen_iUnion ho)).mem_nhds hc] with s h
  change cost r (fiber S s) < a
  simp only [cost,iInf_lt_iff]
  exact ⟨U,h,ho,hd,hh⟩

theorem compact_length {S : Set (ℝ × Plane)} (hs : IsCompact S) :
    Measurable fun t => μH[1] (fiber S t) := by
  simp_rw [covers]
  exact Measurable.iSup fun _ => (compact_cost hs _).measurable

theorem sigma_length {S : Set (ℝ × Plane)} (hs : IsSigmaCompact S) :
    Measurable fun t => μH[1] (fiber S t) := by
  obtain ⟨K,hK,rfl⟩ := hs
  have he (t : ℝ) : μH[1] (fiber (⋃ n, K n) t) = ⨆ n, μH[1] (fiber (accumulate K n) t) := by
    have hu : fiber (⋃ n, K n) t = ⋃ n, fiber (K n) t := by ext; simp [fiber]
    rw [hu,measure_iUnion_eq_iSup_accumulate]
    congr 1
    funext n
    congr 1
    ext
    simp [fiber,accumulate]
  simp_rw [he]
  exact Measurable.iSup fun n => compact_length (isCompact_accumulate hK n)

theorem sigma_open {O : Set (ℝ × Plane)} (ho : IsOpen O) : IsSigmaCompact O := by
  let _ : LocallyCompactSpace O := ho.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

end NonLocalLib.Application.P18.Sections
