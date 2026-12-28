module

public import NonLocalLib.Application.H5PathTransitionMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Chapman–Kolmogorov for transition probabilities

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Testing the operator identity against bounded indicators identifies the entire transition measure, including its diagonal value.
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

theorem FellerData.move_kernel (h : FellerData A L J) (s t : ℝ) :
    Measurable (moveLaw L s t) :=
  h.move_meas.comp ((measurable_const (a:=(s,t))).prodMk measurable_id)

theorem FellerData.move_diagonal (h : FellerData A L J) (s : ℝ) (y : X × ℝ≥0) :
    moveLaw L s s y = Measure.dirac y := by
  ext D hd
  have := h.canonical.move_prob s s y
  have he := h.canonical.transition_now (D.indicator 1) s y
  rw [move_indicator L _ _ _ hd] at he
  rw [← ofReal_measureReal (μ:=moveLaw L s s y),he,Measure.dirac_apply' _ hd]
  by_cases hy : y ∈ D <;> simp [hy]

theorem FellerData.move_bind (h : FellerData A L J)
    (ha : a ≤ s) (hst : s ≤ t) (y : X × ℝ≥0) :
    (moveLaw L a s y).bind (moveLaw L s t) = moveLaw L a t y := by
  ext D hd
  have := h.canonical.move_prob a s y
  have := h.canonical.move_prob a t y
  have hm : Measurable (D.indicator (1 : X × ℝ≥0 → ℝ)) := measurable_one.indicator hd
  have hb : ∀ y, |D.indicator (1 : X × ℝ≥0 → ℝ) y| ≤ 1 := by
    intro x
    by_cases hx : x ∈ D <;> simp [hx]
  have hm' : Measurable (transition L s t (D.indicator 1)) :=
    (h.transition_meas hm).comp ((measurable_const (a:=(s,t))).prodMk measurable_id)
  have hi : Integrable (transition L s t (D.indicator 1)) (moveLaw L a s y) :=
    (integrable_const (1:ℝ)).mono' hm'.aestronglyMeasurable
      (Eventually.of_forall fun q => (Real.norm_eq_abs _).le.trans (h.transition_bound hb s t q))
  have hn : (0 : X × ℝ≥0 → ℝ) ≤ᵐ[moveLaw L a s y] transition L s t (D.indicator 1) :=
    Eventually.of_forall fun q => by rw [move_indicator L _ _ _ hd]; exact measureReal_nonneg
  have he := h.transition_comp ha hst hm hb y
  rw [move_apply L _ _ _ hm',move_indicator L _ _ _ hd] at he
  rw [Measure.bind_apply hd (h.move_kernel s t).aemeasurable,
    ← ofReal_measureReal (μ:=moveLaw L a t y),← he,ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr
  intro q
  have := h.canonical.move_prob s t q
  rw [move_indicator L _ _ _ hd,ofReal_measureReal]

#print axioms FellerData.move_diagonal
#print axioms FellerData.move_bind

end NonLocalLib.Application.H5Path
