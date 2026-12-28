module

public import NonLocalLib.Application.G8Energy
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · Joint probabilities of empty neighborhoods
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [MetricSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {r R A : ℝ} {n : ℕ} {x y : E}

structure Sample (P : Measure X) (μ : Measure E) (Z : ℕ → X → E) : Prop where
  laws : ∀ i, MeasurePreserving (Z i) P μ
  independent : iIndepFun Z P

def voidAt (Z : ℕ → X → E) (n : ℕ) (B : Set E) :=
  ⋂ i ∈ Finset.range n, Z i ⁻¹' Bᶜ

omit [MeasurableSpace X] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem void_iff {B : Set E} {ω : X} : ω ∈ voidAt Z n B ↔ ∀ i < n, Z i ω ∉ B := by
  simp [voidAt]

omit [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P]
  [IsProbabilityMeasure μ] in
theorem Sample.event (h : Sample P μ Z) (n : ℕ) {B : Set E} (hb : MeasurableSet B) :
    MeasurableSet (voidAt Z n B) :=
  MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    (h.laws i).measurable hb.compl

omit [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem Sample.probability (h : Sample P μ Z) (n : ℕ) {B : Set E} (hb : MeasurableSet B) :
    P.real (voidAt Z n B) = (1 - μ.real B)^n := by
  have he := h.independent.measure_inter_preimage_eq_mul (Finset.range n)
    (sets := fun _ => Bᶜ) (fun _ _ => hb.compl)
  rw [Measure.real_def,voidAt,he]
  have hi (i : ℕ) : P (Z i ⁻¹' Bᶜ) = μ Bᶜ :=
    (h.laws i).measure_preimage hb.compl.nullMeasurableSet
  simp_rw [hi]
  rw [Finset.prod_const,Finset.card_range,ENNReal.toReal_pow,← Measure.real_def,
    measureReal_compl hb,probReal_univ]

omit [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem Sample.negative (h : Sample P μ Z) (n : ℕ) {B C : Set E}
    (hb : MeasurableSet B) (hc : MeasurableSet C) (hd : Disjoint B C) :
    P.real (voidAt Z n B ∩ voidAt Z n C) ≤ P.real (voidAt Z n B) * P.real (voidAt Z n C) := by
  have hv : voidAt Z n B ∩ voidAt Z n C = voidAt Z n (B ∪ C) := by
    ext
    simp only [mem_inter_iff,void_iff,mem_union,not_or]
    exact ⟨fun h i hi => ⟨h.1 i hi,h.2 i hi⟩,fun h =>
      ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩⟩
  rw [hv,h.probability n (hb.union hc),h.probability n hb,h.probability n hc,← mul_pow]
  apply pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one)
  rw [measureReal_union hd hc]
  linarith only [mul_nonneg (measureReal_nonneg (μ := μ) (s := B))
    (measureReal_nonneg (μ := μ) (s := C))]

end NonLocalLib.Application.G8.Voids
