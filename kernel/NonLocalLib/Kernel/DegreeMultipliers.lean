module

public import NonLocalLib.Kernel.DegreeLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Multipliers obtained by a continuous change of the degree -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Set CellAverage

structure Multipliers {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : ℕ → X → ℝ) (Q : X → ℝ) : Prop where
  current : ∀ n, Measurable (q n)
  fixed : Measurable Q
  limits : ∀ᵐ x ∂μ, Tendsto (fun n => q n x) atTop (𝓝 (Q x))
  bound : ∃ C : ℝ, 0 ≤ C ∧ (∀ᵐ x ∂μ, ‖Q x‖ ≤ C) ∧
    (∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖q n x‖ ≤ C)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : ℕ → X → ℝ} {w : X → ℝ} {g : ℝ → ℝ}

omit [IsFiniteMeasure μ] in
theorem DegreeLimit.inRange (h : DegreeLimit μ W w) :
    ∃ b B : ℝ, 0 < b ∧ (∀ᵐ x ∂μ, w x ∈ Icc b B) ∧
    (∀ᶠ n in atTop, ∀ᵐ x ∂μ, W n x ∈ Icc b B) := by
  obtain ⟨b,B,hb,_,hr⟩ := h.bounds
  refine ⟨b,B,hb,?_,hr⟩
  obtain ⟨i,hi⟩ := eventually_atTop.mp hr
  have hs : ∀ᵐ x ∂μ, ∀ n, i ≤ n → W n x ∈ Icc b B := by
    apply ae_all_iff.mpr
    intro n
    by_cases he : i ≤ n
    · exact (hi n he).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ h' => False.elim (he h')
  filter_upwards [hs,h.limits] with x hx he
  exact isClosed_Icc.mem_of_tendsto he (eventually_atTop.mpr ⟨i,hx⟩)

omit [IsFiniteMeasure μ] in
theorem DegreeLimit.change (h : DegreeLimit μ W w)
    (hm : Measurable g) (hc : ContinuousOn g (Ioi 0)) :
    Multipliers μ (fun n => g ∘ W n) (g ∘ w) := by
  obtain ⟨b,B,hb,hl,ht⟩ := h.inRange
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := b) (b := B)).exists_bound_of_continuousOn
    (hc.mono (fun _ h => hb.trans_le h.1))
  refine ⟨fun n => hm.comp (h.current n),hm.comp h.fixed,?_,|C|,abs_nonneg _,?_,?_⟩
  · filter_upwards [hl,h.limits] with x hx hx'
    exact (hc.continuousAt (Ioi_mem_nhds (hb.trans_le hx.1))).tendsto.comp hx'
  · exact hl.mono fun _ hx => (hC _ hx).trans (le_abs_self _)
  exact ht.mono fun _ hn => hn.mono fun _ hx => (hC _ hx).trans (le_abs_self _)

omit [IsFiniteMeasure μ] in
theorem DegreeLimit.root (h : DegreeLimit μ W w) :
    Multipliers μ (fun n => (Real.sqrt ∘ W n)) (Real.sqrt ∘ w) :=
  h.change Real.continuous_sqrt.measurable Real.continuous_sqrt.continuousOn

omit [IsFiniteMeasure μ] in
theorem DegreeLimit.invRoot (h : DegreeLimit μ W w) :
    Multipliers μ (fun n x => (Real.sqrt (W n x))⁻¹) (fun x => (Real.sqrt (w x))⁻¹) :=
  h.change Real.continuous_sqrt.measurable.inv
    (Real.continuous_sqrt.continuousOn.inv₀ fun _ hx => (Real.sqrt_pos.mpr hx).ne')

omit [IsFiniteMeasure μ] in
theorem times_mem {u : X → ℝ} (hu : MemLp u 2 μ) (hw : Measurable w)
    {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) : MemLp (fun x => w x*u x) 2 μ := by
  refine (hu.const_mul C).mono (hw.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul,norm_mul,Real.norm_eq_abs C]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (norm_nonneg _)

#print axioms DegreeLimit.root
#print axioms DegreeLimit.invRoot
#print axioms times_mem
end NonLocalLib.Kernel.RadialGraph
