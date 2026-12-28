module

public import NonLocalLib.Application.H3FifthRising
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse paths distinguish clock values

A single event of probability one suffices for all positive rational
observations. Values of the clock itself then agree at unit time, using
the exact inverse event identity even at a jump.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Dependence
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem inverse_rising {U : Ω → ℝ → ℝ} (hp : ∀ ω, Path (U ω))
    (hm : ∀ t ≥ 0, Measurable (fun ω => U ω t)) :
    Rising (fun ω => inverse (U ω)) where
  marg := RandomTime.inverse_measurable hp hm
  start ω := RandomTime.inverse_zero (hp ω)
  nn ω := (hp ω).inverse_nonneg
  mono ω := (hp ω).inverse_monotone
  cont ω := (hp ω).inverse_continuous

theorem separate {S D : ℝ → ℝ} (hs : Path S) (hd : Path D)
    (he : ∀ q : ℚ, 0 < (q:ℝ) → inverse S q = inverse D q) : S 1 ≤ D 1 := by
  by_contra! h
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h
  have hd₁ : 0 < D 1 := hd.start ▸ hd.rising le_rfl zero_le_one zero_lt_one
  have h₃ := (hs.inverse_le_iff zero_le_one).mpr h₂.le
  rw [he q (hd₁.trans h₁)] at h₃
  exact h₁.not_ge ((hd.inverse_le_iff zero_le_one).mp h₃)

theorem dependence {U : Ω → ℝ → ℝ} (hp : ∀ ω, Path (U ω))
    (hm : ∀ t ≥ 0, Measurable (fun ω => U ω t))
    (law : ∀ a : ℝ, ¬ (∀ᵐ ω ∂P, U ω 1 = a)) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ ¬ IndepFun
      (fun ω => inverse (U ω) s) (fun ω => inverse (U ω) t - inverse (U ω) s) P := by
  by_contra! hi
  let X := fun ω => inverse (U ω)
  let m := fun t => ∫ ω, value X t ω ∂P
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q:ℝ) → value X q ω = m q := by
    rw [ae_all_iff]
    intro q
    by_cases h : 0 < (q:ℝ)
    · filter_upwards [(inverse_rising hp hm).rigid hi h] with ω hω _
      exact hω
    · exact Eventually.of_forall fun _ hq => (h hq).elim
  obtain ⟨ω₀,h₀⟩ := hall.exists
  apply law (U ω₀ 1)
  filter_upwards [hall] with ω hω
  have eq : ∀ q : ℚ, 0 < (q:ℝ) → inverse (U ω) q = inverse (U ω₀) q := by
    intro q hq
    exact neg_injective (exp_injective ((hω q hq).trans (h₀ q hq).symm))
  exact le_antisymm (separate (hp ω) (hp ω₀) eq)
    (separate (hp ω₀) (hp ω) (fun q h => (eq q h).symm))

#print axioms dependence

end NonLocalLib.Application.H3.Dependence
