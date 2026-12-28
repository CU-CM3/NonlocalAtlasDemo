module

public import NonLocalLib.Application.H3FifthNonlattice

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Dual linear scaling of the full complex exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

open Function
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {k : E →+ ℝ} {μ : Measure E}
    {p : ℝ → E → ℝ}
open NonLocalLib.Kernel.InverseClock NonLocalLib.Kernel.RandomTime Orbit
variable {U : W → ℝ → ℝ}
variable {V : Type*} {χ : V → (E →+ ℝ)} {ψ : V → ℂ}
variable [NormedSpace ℝ E] [LocallyCompactSpace E] [μ.IsAddHaarMeasure] [μ.InnerRegular]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exponential_injective {a b : ℂ}
    (h : ∀ t : ℝ, 0 < t → Complex.exp (-a*t) = Complex.exp (-b*t)) : a = b := by
  have he (t : ℝ) (ht : t ∈ Ici 0) :
      Complex.exp (-a*t)*1 = Complex.exp (-b*t)*1 := by
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl|hp
    · simp
    rw [h _ hp]
  have hb := (exp_factor_derivative b 1).hasDerivWithinAt.congr he (he _ le_rfl)
  have ha := (exp_factor_derivative a 1).hasDerivWithinAt (s := Ici 0)
  simpa using (ha.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hb.derivWithin (uniqueDiffWithinAt_Ici _))

/-- The operator self-similarity used in the proof. The first operator
acts on positions, the second on frequencies by duality. -/
structure DualDilation (P : Measure Ω) (A : Ω → ℝ → E) (χ : V → (E →+ ℝ)) : Prop where
  spatial : ∀ v, Continuous (χ v)
  zero : χ 0 = 0
  nonzero : ∀ v ≠ 0, χ v ≠ 0
  frequency : ∀ x, Continuous (fun v => χ v x)
  maps : ∀ r > 0, ∃ (R : E ≃L[ℝ] E) (T : V ≃L[ℝ] V),
    (∀ y > 0, P.map (fun ω => A ω (r*y)) = P.map (fun ω => R (A ω y))) ∧
    (∀ v x, χ (T v) x = χ v (R x))

def Exponents (P : Measure Ω) (A : Ω → ℝ → E) (χ : V → (E →+ ℝ)) (ψ : V → ℂ) :=
  ∀ v, ∀ y > 0, fourierTime P A (χ v) y = Complex.exp (-ψ v*y)

omit [IsProbabilityMeasure P] [SecondCountableTopology E] [LocallyCompactSpace E] in
theorem DualDilation.exponents (o : DualDilation P A χ) (h : Increments P A)
    (hs : Exponents P A χ ψ) (hr : 0 < r) :
    ∃ T : V ≃L[ℝ] V, ∀ v, ψ (T v) = (r:ℂ)*ψ v := by
  obtain ⟨R,T,he,ht⟩ := o.maps r hr
  refine ⟨T,fun v => exponential_injective ?_⟩
  intro y hy
  have hm : Measurable (wave (χ v)) := by
    have hc := o.spatial v
    unfold wave
    fun_prop
  have hR : Measurable (fun ω => R (A ω y)) := R.continuous.measurable.comp (h.coordinates _)
  have h₁ : Complex.exp (-((r:ℂ)*ψ v)*y) = Complex.exp (-ψ v*((r*y : ℝ):ℂ)) := by
    rw [Complex.ofReal_mul]
    congr 1
    ring
  rw [h₁,← hs _ _ hy,← hs _ _ (mul_pos hr hy),fourierTime,fourierTime,max_eq_left hy.le,
    max_eq_left (mul_pos hr hy).le,
    ← integral_map (h.coordinates (r*y)).aemeasurable hm.aestronglyMeasurable,he y hy,
    integral_map hR.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  rw [wave,wave,ht]

#print axioms DualDilation.exponents

end Kinetic

end NonLocalLib.Application.H3Fifth
