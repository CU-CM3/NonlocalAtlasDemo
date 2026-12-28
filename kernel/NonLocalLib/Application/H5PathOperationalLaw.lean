module

public import NonLocalLib.Application.H5PathOperationalField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Operational tests on the completed path space

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
The only conditional identities in the input are at deterministic operational times, tested against functions that vanish at infinity. No transition law at a random time is an input.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {J : X × ℝ → Flow X}

def FullTests (F : Flow X) (A : Action (Phase X)) (P : Measure (Path X)) : Prop :=
  ∀ (u b : ℝ≥0) (B : Set (Path X)), MeasurableSet[F u] B → ∀ f : Phase X,
    (∫ p in rawMap P ⁻¹' B, ((fun q : Path X => f (q (u+b))) ∘ rawMap P) p ∂P.completion) =
      ∫ p in rawMap P ⁻¹' B, ((fun q : Path X => A.T b f (q u)) ∘ rawMap P) p ∂P.completion

omit [ProperSpace X] in
theorem FullTests.core (h : FullTests F A P) : FixedTests (coreFlow F) A P := by
  intro u b B hb f
  have he := h u b B hb.1 f
  have h₁ : Measurable (fun p : Path X => f (p (u+b))) :=
    (map_continuous f).measurable.comp (slot_meas (u+b))
  have h₂ : Measurable (fun p : Path X => A.T b f (p u)) :=
    (map_continuous (A.T b f)).measurable.comp (slot_meas u)
  rw [rawMap_integral P hb.2 h₁,rawMap_integral P hb.2 h₂] at he
  exact he

omit [ProperSpace X] in
theorem FixedTests.full (h : FixedTests F A P) (hu : Usual F P) :
    FullTests (completedFlow P F) A P := by
  rintro u b B ⟨D,hd,hD⟩ f
  have he : rawMap P ⁻¹' B =ᵐ[P.completion] rawMap P ⁻¹' D := hD
  have hm := hu.ambient _ _ hd
  have h₁ : Measurable (fun p : Path X => f (p (u+b))) :=
    (map_continuous f).measurable.comp (slot_meas (u+b))
  have h₂ : Measurable (fun p : Path X => A.T b f (p u)) :=
    (map_continuous (A.T b f)).measurable.comp (slot_meas u)
  rw [Measure.restrict_congr_set he,rawMap_integral P hm h₁,rawMap_integral P hm h₂]
  exact h u b _ hd f

structure FullData (A : Action (Phase X)) (L : Family X) (J : X × ℝ → Flow X) : Prop where
  meas : Measurable L
  prob : ∀ z, IsProbabilityMeasure (L z)
  initial : ∀ z, ∀ᵐ p ∂L z, p 0 = z
  regular : ∀ z, ∀ᵐ p ∂L z, Regular p
  adapted : ∀ z, Adapted (J z)
  usual : ∀ z, FullConditions (J z) (L z)
  tests : ∀ z, FullTests (J z) A (L z)

omit [ProperSpace X] in
theorem FullData.raw (h : FullData A L J) :
    FellerData A L (fun z => coreFlow (J z)) :=
  ⟨h.meas,h.prob,h.initial,h.regular,
    fun z u _ hb => ⟨h.adapted z u hb,slot_meas _ hb⟩,
    fun z => (h.usual z).usual,fun z => (h.tests z).core⟩

omit [ProperSpace X] in
theorem FellerData.basis (h : FellerData A L J) :
    FullData A L (fun z => completedFlow (L z) (J z)) :=
  ⟨h.meas,h.prob,h.initial,h.regular,
    fun z u _ hb => completed_self (h.adapted z u hb),
    fun z => (h.usual z).full,fun z => (h.tests z).full (h.usual z)⟩

omit [ProperSpace X] in
theorem Canonical.basis (h : Canonical A L) (hm : Measurable L) :
    FullData A L (full L) :=
  (h.data hm).basis

#print axioms FullData.raw
#print axioms Canonical.basis

end NonLocalLib.Application.H5Path
