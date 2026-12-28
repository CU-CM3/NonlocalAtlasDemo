module

public import NonLocalLib.Application.H5PathPositiveState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Residual transition on the printed state space

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
Joint measurability uses both physical times as variables. The reset branch includes equality of the delay and residual.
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

variable {g : X × ℝ≥0 → ℝ}

def transition (L : Family X) (s t : ℝ) (g : X × ℝ≥0 → ℝ) (y : X × ℝ≥0) :=
  H5RoundTwo.residual (start L false) s t (onResidual g) y.1 y.2

omit [ProperSpace X] [BorelSpace X] in
theorem transition_formula (L : Family X) (s t : ℝ) (g : X × ℝ≥0 → ℝ) (y : X × ℝ≥0) :
    transition L s t g y =
      if t - s < y.2 then g (y.1, ((y.2:ℝ) - (t-s)).toNNReal)
      else ∫ p, g (leading t p) ∂L (y.1,s+y.2) := rfl

theorem FellerData.transition_meas (h : FellerData A L J) (hg : Measurable g) :
    Measurable (fun y : (ℝ × ℝ) × (X × ℝ≥0) =>
      transition L y.1.1 y.1.2 g y.2) := by
  have h₁ := @measurable_fst (ℝ × ℝ) (X × ℝ≥0) inferInstance inferInstance
  have h₂ := @measurable_snd (ℝ × ℝ) (X × ℝ≥0) inferInstance inferInstance
  have hr : Measurable (fun y : (ℝ × ℝ) × (X × ℝ≥0) => (y.2.2:ℝ)) :=
    h₂.snd.coe_nnreal_real
  have hd := h₁.snd.sub h₁.fst
  apply Measurable.ite (measurableSet_lt hd hr)
  · exact hg.comp (h₂.fst.prodMk (hr.sub hd).real_toNNReal)
  exact (h.canonical.measurable_start h.meas (onResidual_meas hg) false).comp
    ((h₂.fst.prodMk (h₁.fst.add hr)).prodMk h₁.snd)

omit [ProperSpace X] [BorelSpace X] in
theorem FellerData.transition_bound (h : FellerData A L J) (hb : ∀ y, |g y| ≤ C)
    (s t : ℝ) (y : X × ℝ≥0) : |transition L s t g y| ≤ C :=
  h.residual_bound (onResidual_bound hb) s t (y.1,y.2)

#print axioms FellerData.transition_meas

end NonLocalLib.Application.H5Path
