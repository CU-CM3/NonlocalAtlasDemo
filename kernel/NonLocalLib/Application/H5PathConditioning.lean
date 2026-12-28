module

public import NonLocalLib.Application.H5PathOptional
public import NonLocalLib.Application.H5PathRestarts
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Conditional integration at a raw stopping time

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1716–1717 and 1720.
DOI 10.1214/13-AOP905.
Only the original space–time process is required to have the strong
Markov test identity. It applies to arbitrary bounded functions of
the available information and the shifted raw path.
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
    {m : Info X} {p : Path X} {d : ℝ}

def lags (b : Bool) (t : ℝ) (f : Payoff X) (p : Path X) :=
  Function.uncurry f (pair b t p)

def AtStop (F : Flow X) (U : Path X → ℝ≥0) (m : Info X) :=
  ∀ B, MeasurableSet[m] B → Sees F U B

def MarkovTest (F : Flow X) (P : Measure (Path X)) (L : Family X) : Prop :=
  ∀ U : Path X → ℝ≥0, Stopping F U → ∀ m : Info X, m ≤ (Subtype.instMeasurableSpace : Info X) → AtStop F U m →
    ∀ B, MeasurableSet[m] B → ∀ g : Path X × Path X → ℝ,
    @Measurable _ _ (m.prod Subtype.instMeasurableSpace) _ g → (∃ C, ∀ z, |g z| ≤ C) →
    (∫ p in B, g (p,future (U p) p) ∂P) =
    ∫ p in B, ∫ q, g (p,q) ∂L (p (U p)) ∂P

structure Observed (F : Flow X) (T : Path X → ℝ) (m : Info X) : Prop where
  ambient : m ≤ (Subtype.instMeasurableSpace : Info X)
  time : Measurable[m] T
  state : Measurable[m] (fun p => tip false (T p) p)
  history : ∀ B, MeasurableSet[m] B → Known F T B

omit [ProperSpace X] [BorelSpace X] in
theorem Observed.optional (h : Observed F T m) : Optional F T :=
  h.history _ MeasurableSet.univ

omit [ProperSpace X] [BorelSpace X] in
theorem Observed.sees (h : Observed F T m) (hu : Usual F P)
    (hr : ∀ᵐ p ∂P, Regular p) : AtStop F (run T) m :=
  fun B hb => hu.lift hr (h.time.mono h.ambient le_rfl) (h.ambient _ hb) (h.history B hb)

theorem lags_integrable [IsFiniteMeasure P]
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (ht : Measurable[Subtype.instMeasurableSpace] T) (b : Bool) :
    Integrable (fun p => lags b (T p) f p) P := by
  apply (integrable_const C).mono'
  · exact (hf.comp ((pair_meas b).comp (ht.prodMk measurable_id))).aestronglyMeasurable
  exact Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hb _)

omit [ProperSpace X] [BorelSpace X] in
theorem conditional_eq [IsFiniteMeasure P] (hm : m ≤ (Subtype.instMeasurableSpace : Info X))
    {g y : Path X → ℝ} (hg : Integrable g P) (hy : Measurable[m] y)
    (hb : ∀ p, |y p| ≤ C)
    (he : ∀ B, MeasurableSet[m] B → (∫ p in B, g p ∂P) = ∫ p in B, y p ∂P) :
    P[g | m] =ᵐ[P] y := by
  have hi : Integrable y P :=
    (integrable_const C).mono' (hy.mono hm le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun p => (Real.norm_eq_abs _).le.trans (hb p))
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hg (fun _ _ _ => hi.integrableOn)
    (fun B h _ => (he B h).symm) hy.aestronglyMeasurable).symm

end NonLocalLib.Application.H5Path
