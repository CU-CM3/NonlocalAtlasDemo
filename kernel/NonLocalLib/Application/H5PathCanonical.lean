module

public import NonLocalLib.Application.H5PathTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The canonical path law under translation

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1711.
DOI 10.1214/13-AOP905.
The inputs are ordinary deterministic-time Markov tests on the
space–time process. No stopping property of the inverse is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

def strip (I : Finset ℝ≥0) (D : ℝ≥0 → Set (X × ℝ)) : Set (Path X) :=
  Subtype.val ⁻¹' (I : Set ℝ≥0).pi D

omit [ProperSpace X] [BorelSpace X] in
theorem strip_meas (I : Finset ℝ≥0) (h : ∀ i, MeasurableSet (D i)) :
    MeasurableSet (strip I D) :=
  measurable_subtypeVal (MeasurableSet.pi I.countable_toSet (fun i _ => h i))

omit [ProperSpace X] [BorelSpace X] in
theorem path_ext [IsFiniteMeasure P] [IsFiniteMeasure Q] (hm : P univ = Q univ)
    (h : ∀ I D, (∀ i, MeasurableSet (D i)) → P (strip I D) = Q (strip I D)) : P = Q := by
  have he : P.map Subtype.val = Q.map Subtype.val := by
    refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
      ?_ (by simpa only [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
        preimage_univ] using hm)
    rintro _ ⟨I,D,hD,rfl⟩
    have hd : ∀ i, MeasurableSet (D i) := fun i => hD i trivial
    have hs := MeasurableSet.pi I.countable_toSet (fun i _ => hd i)
    rw [Measure.map_apply measurable_subtypeVal hs,Measure.map_apply measurable_subtypeVal hs]
    exact h I D hd
  ext S hS
  obtain ⟨C,hC,rfl⟩ := hS
  rw [← Measure.map_apply measurable_subtypeVal hC,← Measure.map_apply measurable_subtypeVal hC,he]

structure Governs (A : Action (Phase X)) (z : X × ℝ) (P : Measure (Path X)) : Prop where
  prob : IsProbabilityMeasure P
  initial : ∀ᵐ p ∂P, p 0 = z
  markov : ∀ (u w : ℝ≥0), u ≤ w → ∀ (I : Finset ℝ≥0), (∀ i ∈ I, i ≤ u) →
    ∀ (D : ℝ≥0 → Set (X × ℝ)), (∀ i, MeasurableSet (D i)) → ∀ f : Phase X,
      (∫ p in strip I D, f (p w) ∂P) =
        ∫ p in strip I D, A.T (w-u) f (p u) ∂P

omit [ProperSpace X] in
theorem movedIntegral (P : Measure (Path X)) (D : ℝ≥0 → Set (X × ℝ))
    (hd : ∀ i, MeasurableSet (D i)) (I : Finset ℝ≥0) (f : Phase X) (c : ℝ) (u : ℝ≥0) :
    (∫ p in strip I D, f (p u) ∂P.map (shift c)) =
      ∫ p in strip I (fun i => move c ⁻¹' D i), translate c f (p u) ∂P := by
  rw [Measure.restrict_map (shift_meas _) (strip_meas I hd),
    integral_map (f:=fun p : Path X => f (p u)) (shift_meas c).aemeasurable
      ((map_continuous f).measurable.comp (slot_meas u)).aestronglyMeasurable]
  rfl

omit [ProperSpace X] in
theorem Governs.moved (h : Governs A z P) (hc : A.Intertwines (translate c)) :
    Governs A (move c z) (P.map (shift c)) := by
  have := h.prob
  refine ⟨⟨by rw [Measure.map_apply (shift_meas c) MeasurableSet.univ,preimage_univ,measure_univ]⟩,?_,?_⟩
  · apply (ae_map_iff (shift_meas c).aemeasurable
      ((slot_meas 0) (measurableSet_singleton (move c z)))).mpr
    exact h.initial.mono fun p hp => congrArg (move c) hp
  intro u w hu I hi D hd f
  rw [movedIntegral _ _ hd,movedIntegral _ _ hd,A.commute hc
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu))]
  exact h.markov _ _ hu I hi _ (fun i => move_meas c (hd i)) _

#print axioms Governs.moved

end NonLocalLib.Application.H5Path
