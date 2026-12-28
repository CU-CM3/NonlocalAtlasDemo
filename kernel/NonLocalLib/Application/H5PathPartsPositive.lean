module

public import NonLocalLib.Application.H5PathFiniteCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Positive and negative parts on a unique jump

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1706 and 1717–1719.
DOI 10.1214/13-AOP905.
On a single charged jump, taking either part commutes with adding
the charges. This avoids assuming summability of an unrestricted
jump series.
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

def up (g : Probe X) (y : (X × ℝ) × (X × ℝ)) := max (g y) 0

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem charge_up (Z : Indicator X) (g : Probe X) (p : Path X) (u : ℝ≥0) :
    charge Z (up g) p u = max (charge Z g p u) 0 := by
  rw [charge,charge]
  split <;> simp [up]

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem charge_neg (Z : Indicator X) (g : Probe X) (p : Path X) (u : ℝ≥0) :
    charge Z (-g) p u = -charge Z g p u := by
  rw [charge,charge]
  split <;> simp

omit [ProperSpace X] [BorelSpace X] in
theorem Alone.up_away (h : Alone P Z g) : Alone P Z (up g) := by
  filter_upwards [h] with p hp
  obtain ⟨v,hv⟩ := hp
  exact ⟨v,fun u hu => by rw [charge_up,hv _ hu,max_self]⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Alone.negated (h : Alone P Z g) : Alone P Z (-g) := by
  filter_upwards [h] with p hp
  obtain ⟨v,hv⟩ := hp
  exact ⟨v,fun u hu => by rw [charge_neg,hv _ hu,neg_zero]⟩

omit [ProperSpace X] [BorelSpace X] in
theorem Alone.parts (h : Alone P Z g) :
    total Z g =ᵐ[P] total Z (up g) - total Z (up (-g)) := by
  filter_upwards [h] with p hp
  obtain ⟨v,hv⟩ := hp
  rw [Pi.sub_apply,total,total,total,tsum_eq_single v hv,
    tsum_eq_single v (fun u hu => by rw [charge_up,hv _ hu,max_self]),
    tsum_eq_single v (fun u hu => by rw [charge_up,charge_neg,hv _ hu,neg_zero,max_self]),
    charge_up,charge_up,charge_neg]
  exact (max_zero_sub_max_neg_zero_eq_self _).symm

omit [ProperSpace X] [BorelSpace X] in
theorem LevySystem.upper [IsFiniteMeasure P] (h : LevySystem P du K Z)
    (hg : Measurable g) (hb : ∀ y, |g y| ≤ C) (ha : Alone P Z g) :
    FiniteTest P du K Z (up g) := by
  refine h.positive (C:=C) (hg.max measurable_const) (fun _ => le_max_right _ _) ?_ ha.up_away
  intro y
  rw [abs_of_nonneg (show 0 ≤ up g y from le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hb y)) ((abs_nonneg _).trans (hb y))

#print axioms Alone.parts

end NonLocalLib.Application.H5Path
