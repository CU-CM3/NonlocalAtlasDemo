module

public import NonLocalLib.Application.I3FifthRunge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Potentials defined only up to null sets

Choose a bounded representative on the whole space from the interior
L-infinity class and return the distributional equation with the
original potential. No global boundedness of the input is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I3.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation Moment

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

open scoped Classical

theorem representative (ho : IsOpen U) {q : X → ℂ}
    (he : MemLp q ⊤ (volume.restrict U)) :
    ∃ r : X → ℂ, (∃ m, L2Multiplier.Bound m r) ∧ ∀ᵐ z, z ∈ U → r z = q z := by
  let m := (eLpNormEssSup q (volume.restrict U)).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let a := he.aestronglyMeasurable.mk q
  have ha : Measurable a := he.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let A := {z | ‖a z‖ ≤ m}
  refine ⟨A.indicator a,⟨m,hm,ha.indicator (measurableSet_le ha.norm measurable_const),?_⟩,?_⟩
  · intro z
    by_cases h : z ∈ A
    · rw [Set.indicator_of_mem h]
      exact h
    rw [Set.indicator_of_notMem h,norm_zero]
    exact hm
  rw [← ae_restrict_iff' ho.measurableSet]
  have hb : eLpNormEssSup q (volume.restrict U) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top he.aestronglyMeasurable]
    exact he.eLpNorm_lt_top.ne
  filter_upwards [he.aestronglyMeasurable.ae_eq_mk,
    ae_le_eLpNormEssSup (f:=q) (μ:=volume.restrict U)] with z hz hl
  have h : z ∈ A := by
    change ‖a z‖ ≤ m
    change q z = a z at hz
    rw [← hz]
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hb hl
  exact (Set.indicator_of_mem h _).trans hz.symm

-- claim: I3-t1-3@1
/-- L² approximation with the potential merely essentially bounded on
the interior, under nonresonance for the original distributional equation.
The weighted smooth part is separate. -/
theorem runge_essential [NeZero n] (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen U) (hu : Bornology.IsBounded U) {V : Set X}
    (hv : IsOpen V) (hi : U ⊆ V) (hne : (V \ closure U).Nonempty)
    {q : X → ℂ} (he : MemLp q ⊤ (volume.restrict U))
    (unique : ∀ u : space s U, ∀ g : Data X,
      (∀ᵐ z, z ∈ U → g z = q z * field s u z) →
      (∀ φ : 𝓢(X,ℂ), Test U φ →
        Lp.toTemperedDistribution g φ = -realize (-s) (laplace s u) φ) → u = 0)
    (x : Data X) (hx : ∀ᵐ z, z ∉ U → x z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y g : Data X, (∀ᵐ z, z ∉ V → field s y z = 0) ∧
      (∀ᵐ z, z ∈ U → g z = q z * field s y z) ∧
      (∀ φ : 𝓢(X,ℂ), Test U φ →
        Lp.toTemperedDistribution g φ = -realize (-s) (laplace s y) φ) ∧
      ‖restrictField s U y - x‖ < ε := by
  obtain ⟨r,⟨m,hr⟩,heq⟩ := representative ho he
  have hzero (u : space s U) (hp : ∀ φ : 𝓢(X,ℂ), Test U φ →
      Lp.toTemperedDistribution (L2Multiplier.op volume m r (field s u)) φ =
        -realize (-s) (laplace s u) φ) : u = 0 := by
    refine unique u _ ?_ hp
    filter_upwards [hr.apply_ae (field s u),heq] with z hz hz' h
    rw [hz,hz' h]
  obtain ⟨y,g,hy,hg,hp,ht⟩ := runge_l2 hs hl ho hu hv hi hne hr hzero x hx hε
  refine ⟨y,g,hy,?_,hp,ht⟩
  filter_upwards [hg,heq] with z hz hz' h
  rw [hz h,hz' h]

#print axioms runge_essential

end NonLocalLib.Application.I3.Exterior
