module

public import NonLocalLib.Application.H5PathMixture
public import NonLocalLib.Application.H5PathDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Evolution of the path after stopping

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
First apply the one-step result at U+u, testing it on the observed
event and on a finite cylinder of the restarted path up to u.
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


variable {U V : Path X → ℝ≥0} {b : ℝ≥0}

theorem FixedTests.after [IsFiniteMeasure P] (h : FixedTests F A P)
    (hu : Usual F P) (ha : Adapted F) (hr : ∀ᵐ p ∂P, Regular p)
    (hs : Stopping F U) (hb : MeasurableSet[stopped F U hs] B) :
    Evolves A ((P.restrict B).map (onward U)) := by
  intro u w hw I hi D hd f
  have hs' := hu.delay_stop hs u
  have hm := onward_meas (hu.time_meas hs)
  have hB : MeasurableSet[stopped F (delay U u) hs'] B :=
    ⟨hb.1,hb.2.later hs' fun _ => le_self_add⟩
  have hC := (hu.future_strip ha hr hs hi hd).inter hB
  have ep := h.stopping hu hr hs' hC.2 (w-u) f
  rw [Measure.restrict_map hm (strip_meas I hd),Measure.restrict_restrict (hm (strip_meas I hd)),
    integral_map (f:=fun p : Path X => f (p w)) hm.aemeasurable
      ((map_continuous f).measurable.comp (slot_meas w)).aestronglyMeasurable,
    integral_map (f:=fun p : Path X => A.T (w-u) f (p u)) hm.aemeasurable
      ((map_continuous _).measurable.comp (slot_meas u)).aestronglyMeasurable]
  refine Eq.trans ?_ (ep.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hr] with p hp
    simp only [onward,hp.future_apply,delay,add_assoc,add_tsub_cancel_of_le hw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hr] with p hp
  simp only [onward,hp.future_apply,delay,NNReal.coe_sub hw]

#print axioms FixedTests.after

end NonLocalLib.Application.H5Path
