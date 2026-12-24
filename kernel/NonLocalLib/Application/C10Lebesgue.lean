module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Balls NonLocalLib.Application.C10.Average NonLocalLib.Application.C10.Derivative NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Lebesgue

variable {n : ℕ} {s : ℝ} {E B Ω : Set (Space n)}

/-- All integral tests depend only on the Lebesgue class of E. -/
theorem classTests (h : E =ᵐ[volume] B) (s : ℝ) (U : Set (Space n)) :
    perimeterTests s E U = perimeterTests s B U := by
  simp only [perimeterTests,Measure.restrict_congr_set h]

theorem classAction (h : E =ᵐ[volume] B) (s : ℝ) (φ : Space n → Space n) :
    (∫ x, charField E x * div s φ x) = ∫ x, charField B x * div s φ x := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  by_cases h' : x ∈ E <;> simp [charField,h',← hx]

theorem classRegion (h : E =ᵐ[volume] B) (s : ℝ) (U : Set (Space n))
    (D : VectorMeasure (Space n) (Space n)) :
    RegionPolar s E U D ↔ RegionPolar s B U D := by
  simp only [RegionPolar,OnRegion,classAction h]

theorem classLocal (h : E =ᵐ[volume] B) (s : ℝ) :
    LocallyFinitePerimeter s E ↔ LocallyFinitePerimeter s B := by
  simp only [LocallyFinitePerimeter,classTests h]

theorem classCut (h : E =ᵐ[volume] B) (s : ℝ) (U : Set (Space n))
    (D : VectorMeasure (Space n) (Space n)) :
    Polar s (charField (E ∩ U)) D ↔ Polar s (charField (B ∩ U)) D := by
  have h' : E ∩ U =ᵐ[volume] B ∩ U := ae_eq_set_inter h (ae_of_all _ fun _ => Iff.rfl)
  simp only [Polar,represents,classAction h']

-- claim: C10-t4-2@1
/-- Theorem 4.2 for Lebesgue measurable sets, with a
finite fractional perimeter measure and the open-set formula
for its variation. Null changes of representatives preserve
all tests in the distributional equation. -/
theorem gaussGreenLebesgue [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : NullMeasurableSet E volume) (hΩ : IsOpen Ω) :
    (BddAbove (perimeterTests s E Ω) ↔ ∃ D, RegionPolar s E Ω D) ∧
    ∀ D, RegionPolar s E Ω D → D.variation.Regular ∧
      (∃ v, D = D.variation.withDensityᵥ v ∧ Integrable v D.variation ∧
        (∀ᵐ x ∂D.variation, ‖v x‖ = 1) ∧
        ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ x in E, div s φ x) = -(∫ x in Ω, ⟪φ x,v x⟫ ∂D.variation)) ∧
      ∀ U : Set (Space n), IsOpen U → U ⊆ Ω →
        BddAbove (perimeterTests s E U) ∧ sSup (perimeterTests s E U) = D.variation.real U := by
  obtain ⟨B,_,hB,h⟩ := hE.exists_measurable_superset_ae_eq
  simpa only [classTests h,classRegion h,Measure.restrict_congr_set h] using
    gaussGreen hs hs' hB hΩ

#print axioms gaussGreenLebesgue

-- claim: C10-t5-2@1
/-- Theorem 5.2 for Lebesgue measurable sets. The admissible radii
work for all compact Lipschitz test fields simultaneously. -/
theorem integrationOnBallsLebesgue [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : NullMeasurableSet E volume) (h : LocallyFinitePerimeter s E) (a : Space n) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      (∃ D, RegionPolar s E (ball a (r+2)) D) ∧
      ∀ Ω : Set (Space n), closedBall a (r+1) ⊆ Ω →
      ∀ D, RegionPolar s E Ω D →
      ∀ v, OnRegion s E Ω D.variation v → (∀ᵐ x ∂D.variation, ‖v x‖ = 1) →
      ∀ (φ : Space n → Space n) (L : ℝ≥0), LipschitzWith L φ → HasCompactSupport φ →
        let w := charField (ball a r)
        (∫ x in E ∩ ball a r, div s φ x) + (∫ x in E, ⟪φ x,grad s w x⟫) +
          (∫ x in E, correction s w φ x) = -(∫ x in ball a r, ⟪φ x,v x⟫ ∂D.variation) := by
  obtain ⟨B,_,hB,he⟩ := hE.exists_measurable_superset_ae_eq
  have h' := integrationOnBalls hs hs' hB ((classLocal he s).mpr h) a
  have hi (U : Set (Space n)) : B ∩ U =ᵐ[volume] E ∩ U :=
    ae_eq_set_inter he (ae_of_all _ fun _ => Iff.rfl)
  simpa only [classRegion he,OnRegion,classAction he,Measure.restrict_congr_set he,
    Measure.restrict_congr_set (hi _)] using h'

#print axioms integrationOnBallsLebesgue

-- claim: C10-t5-3@1
/-- Theorem 5.3, (5.8) and (5.9), for Lebesgue measurable sets.
Passing to a representative preserves the same derivative measures,
the same reduced-boundary normals and both dimensional constants. -/
theorem decayLebesgue [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ E : Set (Space n), NullMeasurableSet E volume → LocallyFinitePerimeter s E →
      ∀ a : Space n, (∃ D, RegionPolar s E (ball a 3) D) ∧
      ∀ D, RegionPolar s E (ball a 3) D → ReducedAt D a →
      ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
        D.variation.real (ball a r) ≤ A * r^((n:ℝ)-s) ∧
        ∃ F, Polar s (charField (E ∩ ball a r)) F ∧
          F.variation.real univ ≤ B * r^((n:ℝ)-s) := by
  obtain ⟨A,C,hA,hC,h⟩ := decay (n:=n) hs hs'
  refine ⟨A,C,hA,hC,?_⟩
  intro E hE hloc a
  obtain ⟨B,_,hB,he⟩ := hE.exists_measurable_superset_ae_eq
  simpa only [classRegion he,classCut he] using h B hB ((classLocal he s).mpr hloc) a

#print axioms decayLebesgue

end Lebesgue

end NonLocalLib.Application.C10
