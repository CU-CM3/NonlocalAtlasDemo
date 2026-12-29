module
public import NonLocalLib.Kernel.SpecialLine
public import NonLocalLib.Kernel.LineParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gluing almost everywhere constants over disconnected open subsets of a line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {r w f g : ℝ → ℝ}

theorem local_full_patch {P : ℝ → Prop} {x : ℝ}
    (h : ∀ᶠ t in 𝓝 x ⊓ ae (volume : Measure ℝ), P t) :
    ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ∀ᵐ t ∂volume, t ∈ V → P t := by
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_inf_iff.mp h
  obtain ⟨V,hV,ho,hx⟩ := _root_.mem_nhds_iff.mp hA
  refine ⟨V,ho,hx,?_⟩
  filter_upwards [hB] with t ht h
  exact show t ∈ {y | P y} from hAB.symm ▸ (show t ∈ A ∩ B from ⟨hV h,ht⟩)

theorem local_full_global {P : ℝ → Prop}
    (h : ∀ x : ℝ, ∀ᶠ t in 𝓝 x ⊓ ae (volume : Measure ℝ), P t) :
    ∀ᵐ t ∂volume, P t := by
  choose V ho hx hp using fun x => local_full_patch (h x)
  obtain ⟨I,hI,he⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  have hq : ∀ᵐ t ∂volume, ∀ i ∈ I, t ∈ V i → P t :=
    (ae_ball_iff hI).mpr fun i _ => hp i
  filter_upwards [hq] with t ht
  have hh : t ∈ ⋃ i ∈ I, V i := he.symm ▸ mem_iUnion.mpr ⟨t,hx t⟩
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hh
  exact ht i hi hi'

theorem local_full_witness {P : ℝ → Prop} {x : ℝ}
    (h : ∀ᶠ t in 𝓝 x ⊓ ae (volume : Measure ℝ), P t) : ∃ t, P t := by
  obtain ⟨V,ho,hx,hp⟩ := local_full_patch h
  by_contra! hn
  exact (ho.measure_pos volume ⟨x,hx⟩).ne' (measure_mono_null
    (show V ⊆ {t | ¬ (t ∈ V → P t)} from fun t ht hq => hn t (hq ht)) (ae_iff.mp hp))

theorem local_constants (ho : IsOpen U)
    (h : ∀ x ∈ U, ∃ b : ℝ, ∀ᶠ t in 𝓝 x ⊓ ae (volume : Measure ℝ), r t = b) :
    ∃ c : ℝ → ℝ, (∀ x ∈ U, ∀ᶠ t in 𝓝 x, c t = c x) ∧
      (∀ x ∈ U, ∀ᶠ t in 𝓝 x ⊓ ae (volume : Measure ℝ), r t = c x) := by
  choose! c hc using h
  refine ⟨c,?_,hc⟩
  intro x hx
  obtain ⟨V,hv,hy,hr⟩ := local_full_patch (hc x hx)
  filter_upwards [ho.mem_nhds hx,hv.mem_nhds hy] with y hu hz
  have hg : ∀ᶠ t in 𝓝 y ⊓ ae (volume : Measure ℝ), r t = c x := by
    filter_upwards [Eventually.filter_mono inf_le_left (hv.mem_nhds hz),
      Eventually.filter_mono inf_le_right hr] with t ht hh
    exact hh ht
  obtain ⟨t,ht,hh⟩ := local_full_witness ((hc y hu).and hg)
  exact ht.symm.trans hh

#print axioms local_full_patch
#print axioms local_full_global
#print axioms local_full_witness
#print axioms local_constants

end NonLocalLib.Kernel.Slicing
