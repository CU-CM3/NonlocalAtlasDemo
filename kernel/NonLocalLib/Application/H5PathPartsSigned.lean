module

public import NonLocalLib.Application.H5PathPartsPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Signed compensation by subtracting the two finite parts

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1706 and 1717–1719.
DOI 10.1214/13-AOP905.
Integrability at the product level and at almost every inner mark
integral are consequences of nonnegative compensation for the two
parts of a single-charge test.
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

omit [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem subtract_parts (g : Probe X) (q : (X × ℝ) × (X × ℝ)) :
    up g q - up (-g) q = g q :=
  max_zero_sub_max_neg_zero_eq_self _

omit [ProperSpace X] [BorelSpace X] in
theorem intensity_parts (hp : FiniteTest P du K Z (up g))
    (hn : FiniteTest P du K Z (up (-g))) :
    intensity Z K g =ᵐ[P.prod du] intensity Z K (up g) - intensity Z K (up (-g)) := by
  filter_upwards [hp.2.2.1,hn.2.2.1] with a h₁ h₂
  rw [Pi.sub_apply,intensity,intensity,intensity,spend,spend,spend]
  by_cases h : a ∈ Z
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,← integral_sub (h₁ h) (h₂ h)]
    exact integral_congr_ae (Eventually.of_forall fun _ => (subtract_parts g _).symm)
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,sub_zero]

omit [ProperSpace X] [BorelSpace X] in
theorem LevySystem.signed [IsFiniteMeasure P] (h : LevySystem P du K Z)
    (hg : Measurable g) (hb : ∀ y, |g y| ≤ C) (ha : Alone P Z g) :
    Integrable (intensity Z K g) (P.prod du) ∧
    (∫ p, total Z g p ∂P) = ∫ a, intensity Z K g a ∂P.prod du := by
  have hp := h.upper hg hb ha
  have hn := h.upper (g:=-g) (C:=C) hg.neg (fun y => by simpa using hb y) ha.negated
  have he := intensity_parts hp hn
  refine ⟨(hp.2.1.sub hn.2.1).congr he.symm,?_⟩
  rw [integral_congr_ae ha.parts,integral_congr_ae he]
  simp only [Pi.sub_apply]
  rw [integral_sub hp.1 hn.1,integral_sub hp.2.1 hn.2.1,hp.2.2.2,hn.2.2.2]

#print axioms LevySystem.signed

end NonLocalLib.Application.H5Path
