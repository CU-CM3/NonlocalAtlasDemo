module

public import NonLocalLib.Application.P4Loads
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# P4 — localization of work identities

Axis tests supported on measurable subsets detect equality almost everywhere,
including on the interaction region. No continuity or a priori L² assumption
on the two force densities is used in this step.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

variable {Ω D : Set V} {f g : V → V}

theorem load_congr (v : Fields s) (h : f =ᵐ[dom Ω] g) :
    loadOn Ω f v = loadOn Ω g v := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem load_zero {v : Fields s} (f : V → V) (h : fixedOn D v) : loadOn D f v = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  rw [hx,inner_zero_right]
  rfl

theorem split_work {v : Fields s} (hi : D ⊆ s) (hm : MeasurableSet D)
    (hf : testable s f v) :
    loadOn s f v = loadOn (s \ D) f v + loadOn D f v := by
  unfold loadOn
  rw [setIntegral_sdiff hm (show IntegrableOn (fun x => ⟪f x,v x⟫) s volume from hf) hi,
    sub_add_cancel]

/-- Realize the indicator of a coordinate as a legal test in the whole space. -/
theorem axis_probe [IsFiniteMeasure (dom s)] (ho : Ω ⊆ s) (hd : D ⊆ s)
    (hm : MeasurableSet Ω) (hn : MeasurableSet D) (h : Disjoint Ω D)
    (i : Axis) {t : Set V} (ht : MeasurableSet t) :
    ∃ v : Fields s, fixedOn D v ∧ ∀ b : V → V,
      (fun x => ⟪b x,v x⟫) =ᵐ[dom Ω] t.indicator (fun x => b x i) := by
  have hi : MemLp ((t ∩ Ω).indicator (fun _ => axis i)) 2 (dom s) :=
    MemLp.indicator (ht.inter hm).nullMeasurableSet (memLp_const _)
  let v := hi.toLp _
  have hv : (v : V → V) =ᵐ[dom s] (t ∩ Ω).indicator (fun _ => axis i) :=
    MemLp.coeFn_toLp hi
  refine ⟨v,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) hn,
      hv.filter_mono (ae_mono (Measure.restrict_mono_set _ hd))] with x hx he
    rw [he,indicator_of_notMem (show x ∉ t ∩ Ω from fun m =>
      Set.disjoint_left.mp h m.2 hx)]
  intro b
  filter_upwards [ae_restrict_mem (μ:=volume) hm,
    hv.filter_mono (ae_mono (Measure.restrict_mono_set _ ho))] with x hx he
  by_cases hxt : x ∈ t
  · rw [he,indicator_of_mem (show x ∈ t ∩ Ω from ⟨hxt,hx⟩),indicator_of_mem hxt,inner_axis]
  rw [he,indicator_of_notMem (show x ∉ t ∩ Ω from fun m => hxt m.1),
    inner_zero_right,indicator_of_notMem hxt]

theorem detected [IsFiniteMeasure (dom s)] (ho : Ω ⊆ s) (hd : D ⊆ s)
    (hm : MeasurableSet Ω) (hn : MeasurableSet D) (h : Disjoint Ω D)
    (tests : ∀ v : Fields s, fixedOn D v → testable Ω f v ∧ testable Ω g v ∧
      loadOn Ω f v = loadOn Ω g v) : f =ᵐ[dom Ω] g := by
  have coord (i : Axis) : ∀ᵐ x ∂dom Ω, f x i = g x i := by
    obtain ⟨v,hv,he⟩ := axis_probe ho hd hm hn h i MeasurableSet.univ
    obtain ⟨hf,hg,_⟩ := tests v hv
    simp only [indicator_univ] at he
    apply Integrable.ae_eq_of_forall_setIntegral_eq (fun x => f x i) (fun x => g x i)
      (Integrable.congr hf (he f)) (Integrable.congr hg (he g))
    intro t ht _
    obtain ⟨y,hy,hk⟩ := axis_probe ho hd hm hn h i ht
    have eq := (tests y hy).2.2
    unfold loadOn at eq
    rwa [integral_congr_ae (hk f),integral_congr_ae (hk g),integral_indicator ht,
      integral_indicator ht] at eq
  filter_upwards [ae_all_iff.mpr coord] with x hx
  exact PiLp.ext hx

end NonLocalLib.Application.P4.Body
