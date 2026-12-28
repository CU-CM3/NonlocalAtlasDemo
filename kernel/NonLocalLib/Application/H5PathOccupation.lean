module

public import NonLocalLib.Application.H5PathJumpTest
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The occupation measure and a null time slice

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1704–1705 and 1708.
DOI 10.1214/13-AOP905.
Push the time–path measure forward at the pre-jump state as in
Section 2.1. Every level set of that clock has at most one point.
Thus including s = t in the occupation integral costs nothing.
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

variable {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

def pre (z : Path X × ℝ≥0) := sample true z.2 z.1

def occupation (P : Measure (Path X)) (du : Measure ℝ≥0) :=
  (P.prod du).map pre

theorem pre_meas : Measurable (pre (X:=X)) :=
  (sample_meas true).comp measurable_swap

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.before_self (hp : Regular p) (u : ℝ≥0) :
    (sample true u p).2 ≤ (p u).2 := by
  refine le_of_tendsto' (hp.converges true u).snd_nhds ?_
  intro n
  rcases eq_zero_or_pos u with he|he
  · rw [he,time_zero]
  exact (hp.strict (show _ ∧ timeAt true n u < u from
    Or.resolve_left (time_bounds true n u) he.ne').2).le

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.strict_left (hp : Regular p) :
    StrictMono (fun u => (sample true u p).2) := by
  intro u v huv
  obtain ⟨w,hw,hw'⟩ := exists_between huv
  exact (hp.before_self u).trans_lt ((hp.strict hw).trans_le (hp.left_between hw'))

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.left_ge (hp : Regular p) (u : ℝ≥0) :
    (p 0).2 ≤ (sample true u p).2 := by
  simpa only [sample_zero] using hp.strict_left.monotone (show 0 ≤ u from zero_le)

theorem occupation_null [SFinite P] [SFinite du] [NullSingletonClass du]
    (hr : ∀ᵐ p ∂P, Regular p) (t : ℝ) :
    occupation P du {z | z.2 = t} = 0 := by
  have hs : MeasurableSet {z : X × ℝ | z.2 = t} :=
    measurable_snd (measurableSet_singleton _)
  rw [occupation,Measure.map_apply pre_meas hs,Measure.prod_apply (pre_meas hs)]
  refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (by simp)
  filter_upwards [hr] with p hp
  have ht : Set.Subsingleton {u | (sample true u p).2 = t} := by
    intro u hu v hv
    exact hp.strict_left.injective (Eq.trans hu (Eq.symm hv))
  exact ht.countable.measure_zero du

#print axioms occupation_null

end NonLocalLib.Application.H5Path
