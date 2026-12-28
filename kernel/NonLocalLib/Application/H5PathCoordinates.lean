module

public import NonLocalLib.Application.H5PathFellerData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Residual transition as a bounded measurable operator

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1708–1709.
DOI 10.1214/13-AOP905.
Extending payoffs by replacing negative residuals with zero realizes
every bounded measurable payoff on the physical state space. No
negative residual is encountered along a regular leading path.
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

def onResidual (g : X × ℝ≥0 → ℝ) : Payoff X := fun x r => g (x,r.toNNReal)

omit [ProperSpace X] [BorelSpace X] [NormedAddCommGroup X] in
theorem onResidual_meas {g : X × ℝ≥0 → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry (onResidual g)) :=
  hg.comp (measurable_fst.prodMk measurable_snd.real_toNNReal)

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] [NormedAddCommGroup X] in
theorem onResidual_bound {g : X × ℝ≥0 → ℝ} (hg : ∀ x, |g x| ≤ C) :
    ∀ z, |Function.uncurry (onResidual g) z| ≤ C :=
  fun _ => hg _

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem Regular.residual_nonneg (hp : Regular p) (t : ℝ) : 0 ≤ (pair false t p).2 := by
  simp only [pair,tip,hp.after,Bool.false_eq_true,ite_false]
  exact sub_nonneg.mpr (hp.reaches t)

theorem FellerData.residual_meas (h : FellerData A L J)
    (hf : Measurable (Function.uncurry f)) (s t : ℝ) :
    Measurable (Function.uncurry (residual (start L false) s t f)) := by
  apply Measurable.ite (measurableSet_lt measurable_const measurable_snd)
  · exact hf.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))
  exact (h.canonical.measurable_start h.meas hf false).comp
    ((measurable_fst.prodMk (measurable_const.add measurable_snd)).prodMk measurable_const)

omit [ProperSpace X] [BorelSpace X] in
theorem FellerData.residual_bound (h : FellerData A L J)
    (hb : ∀ z, |Function.uncurry f z| ≤ C) (s t : ℝ) (y : X × ℝ) :
    |Function.uncurry (residual (start L false) s t f) y| ≤ C := by
  rcases y with ⟨x,r⟩
  rw [Function.uncurry_apply_pair,H5RoundTwo.residual]
  split
  · exact hb (x,r-(t-s))
  exact h.canonical.bound hb false (s+r) t x

#print axioms FellerData.residual_meas

end NonLocalLib.Application.H5Path
