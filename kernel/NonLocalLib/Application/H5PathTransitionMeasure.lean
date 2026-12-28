module

public import NonLocalLib.Application.H5PathObservationField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The transition probabilities

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
A deterministic countdown gives a point mass. Once the countdown ends, the transition is a pushforward of the path law. Testing against indicators gives joint measurability of the measures.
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

variable {g : X × ℝ≥0 → ℝ} {D' : Set (X × ℝ≥0)}

def moveLaw (L : Family X) (s t : ℝ) (y : X × ℝ≥0) : Measure (X × ℝ≥0) :=
  if t - s < y.2 then Measure.dirac (y.1, ((y.2:ℝ) - (t-s)).toNNReal)
  else (L (y.1,s+y.2)).map (leading t)

theorem leading_meas (t : ℝ) : Measurable (leading (X:=X) t) :=
  stateOf_meas.comp (pair_at false t)

theorem Canonical.move_prob (h : Canonical A L) (s t : ℝ) (y : X × ℝ≥0) :
    IsProbabilityMeasure (moveLaw L s t y) := by
  rw [moveLaw]
  split
  · infer_instance
  have := (h.laws (y.1,s+y.2)).prob
  exact (Measure.isProbabilityMeasure_map_iff (leading_meas t).aemeasurable).mpr this

theorem move_apply (L : Family X) (s t : ℝ) (y : X × ℝ≥0) (hg : Measurable g) :
    transition L s t g y = ∫ q, g q ∂moveLaw L s t y := by
  rw [transition_formula,moveLaw]
  split
  · rw [integral_dirac]
  rw [integral_map (leading_meas t).aemeasurable hg.aestronglyMeasurable]

theorem move_indicator (L : Family X) (s t : ℝ) (y : X × ℝ≥0) (hd : MeasurableSet D') :
    transition L s t (D'.indicator 1) y = (moveLaw L s t y).real D' := by
  have hm : Measurable (D'.indicator (1 : X × ℝ≥0 → ℝ)) := measurable_one.indicator hd
  rw [move_apply L _ _ _ hm,integral_indicator_one hd]

theorem FellerData.move_meas (h : FellerData A L J) :
    Measurable (fun y : (ℝ × ℝ) × (X × ℝ≥0) => moveLaw L y.1.1 y.1.2 y.2) := by
  apply Measure.measurable_of_measurable_coe
  intro D hd
  have hm : Measurable (D.indicator (1 : X × ℝ≥0 → ℝ)) := measurable_one.indicator hd
  have he : (fun y : (ℝ × ℝ) × (X × ℝ≥0) => moveLaw L y.1.1 y.1.2 y.2 D) =
      fun y => ENNReal.ofReal (transition L y.1.1 y.1.2 (D.indicator 1) y.2) := by
    funext y
    have := h.canonical.move_prob y.1.1 y.1.2 y.2
    rw [move_indicator L _ _ _ hd,ofReal_measureReal]
  rw [he]
  exact (h.transition_meas hm).ennreal_ofReal

#print axioms FellerData.move_meas

end NonLocalLib.Application.H5Path
