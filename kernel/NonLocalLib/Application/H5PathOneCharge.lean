module

public import NonLocalLib.Application.H5PathLevySystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · A single bounded charge has finite expectation

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1706 and 1717–1719.
DOI 10.1214/13-AOP905.
When a test pays at most once on each path, its total nonnegative
jump cost is integrable regardless of whether the full jump activity
has finite mass.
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

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

omit [ProperSpace X] [BorelSpace X] in
theorem Alone.value (h : Alone P Z g) (hn : ∀ y, 0 ≤ g y) (hb : ∀ y, |g y| ≤ C) :
    ∀ᵐ p ∂P, (positiveJumps Z g p).toReal = total Z g p ∧
      positiveJumps Z g p ≤ ENNReal.ofReal C := by
  filter_upwards [h] with p hp
  obtain ⟨v,hv⟩ := hp
  have he (u : ℝ≥0) (hu : u ≠ v) : ENNReal.ofReal (charge Z g p u) = 0 := by
    rw [hv u hu,ENNReal.ofReal_zero]
  rw [positiveJumps,total,tsum_eq_single v he,tsum_eq_single v hv]
  rw [charge]
  split
  · exact ⟨ENNReal.toReal_ofReal (hn _),ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (hb _))⟩
  simp

omit [ProperSpace X] [BorelSpace X] in
theorem Alone.finite [IsFiniteMeasure P] (h : Alone P Z g)
    (hn : ∀ y, 0 ≤ g y) (hb : ∀ y, |g y| ≤ C) :
    (∫⁻ p, positiveJumps Z g p ∂P) ≠ ∞ := by
  have hle : (∫⁻ p, positiveJumps Z g p ∂P) ≤ ∫⁻ _ : Path X, ENNReal.ofReal C ∂P :=
    lintegral_mono_ae ((h.value hn hb).mono fun _ hp => hp.2)
  exact ne_of_lt (lt_of_le_of_lt hle (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))

#print axioms Alone.finite

end NonLocalLib.Application.H5Path
