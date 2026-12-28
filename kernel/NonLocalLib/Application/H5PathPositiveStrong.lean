module

public import NonLocalLib.Application.H5PathPositiveLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Strong Markov property on the nonnegative state space

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
The conditional random variable is written directly as the transition operator evaluated at the observed state, with the completed field cut at the chosen time.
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

def Time (H : ℝ → Info X) (T : Path X → ℝ) : Prop :=
  ∀ t, MeasurableSet[H t] {p | T p ≤ t}

@[instance_reducible]
def atTime (h : FellerData A L J) (z : X × ℝ) (T : Path X → ℝ)
    (ht : Time (history h z) T) : MeasurableSpace (NullMeasurableSpace (Path X) (L z)) :=
  completeStop (L z) (J z) T (h.isOptional ht)

omit [ProperSpace X] [BorelSpace X] in
theorem event_atTime (h : FellerData A L J) (z : X × ℝ) (T : Path X → ℝ)
    (ht : Time (history h z) T) (B : Set (Path X)) :
    MeasurableSet[atTime h z T ht] (rawMap (L z) ⁻¹' B) ↔
    ∀ t, MeasurableSet[history h z t] (B ∩ {p | T p ≤ t}) := Iff.rfl

theorem FellerData.positive_strong (h : FellerData A L J) (ht : Time (history h z) T)
    (hd : 0 ≤ d) (hg : Measurable g) (hb : ∀ y, |g y| ≤ C) :
    (L z).completion[(fun p => g (leading (T p+d) p)) ∘ rawMap (L z) | atTime h z T ht]
      =ᵐ[(L z).completion] (fun p => transition L (T p) (T p+d) g
        (leading (T p) p)) ∘ rawMap (L z) := by
  have he := h.completed (h.isOptional ht) (onResidual_meas hg) (onResidual_bound hb) hd
  refine he.trans ?_
  change predict L T d (onResidual g) =ᵐ[L z] fun p =>
    transition L (T p) (T p+d) g (leading (T p) p)
  filter_upwards [h.regular z] with p hp
  rw [predict,transition,hp.leading_snd]
  rfl

def LeftContinuousAtLimits (H : ℝ → Info X) (P : Measure (Path X)) : Prop :=
  ∀ (S : ℕ → Path X → ℝ) (T : Path X → ℝ), (∀ n, Time H (S n)) → Time H T →
    (∀ᵐ p ∂P, Monotone (fun n => S n p) ∧ Tendsto (fun n => S n p) atTop (𝓝 (T p))) →
    ∀ᵐ p ∂P, Tendsto (fun n => leading (S n p) p) atTop (𝓝 (leading (T p) p))

theorem FellerData.positive_quasi (h : FellerData A L J) (z : X × ℝ) :
    LeftContinuousAtLimits (history h z) (L z) := by
  intro S T hs ht hw
  have he := h.augmented_quasi z S T (fun n => h.isOptional (hs n)) (h.isOptional ht) hw
  exact he.mono fun _ hp => (stateOf_cont.tendsto _).comp hp

#print axioms FellerData.positive_strong
#print axioms FellerData.positive_quasi

end NonLocalLib.Application.H5Path
