module

public import NonLocalLib.Application.H5PathOneCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Finiteness of the corresponding intensity

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1706 and 1717–1719.
DOI 10.1214/13-AOP905.
Pass from nonnegative compensation to ordinary integrals only
after establishing finiteness on both sides. This also gives the
inner integrability needed to subtract positive and negative parts.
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

def FiniteTest (P : Measure (Path X)) (du : Measure ℝ≥0)
    (K : JumpLaw X) (Z : Indicator X) (g : Probe X) : Prop :=
  Integrable (total Z g) P ∧ Integrable (intensity Z K g) (P.prod du) ∧
  (∀ᵐ a ∂P.prod du, a ∈ Z →
    Integrable (fun q => g (sample true a.2 a.1,q)) (K (sample true a.2 a.1))) ∧
  (∫ p, total Z g p ∂P) = ∫ a, intensity Z K g a ∂P.prod du

omit [ProperSpace X] [BorelSpace X] in
theorem LevySystem.positive [IsFiniteMeasure P] (h : LevySystem P du K Z)
    (hg : Measurable g) (hn : ∀ y, 0 ≤ g y) (hb : ∀ y, |g y| ≤ C)
    (ha : Alone P Z g) : FiniteTest P du K Z g := by
  obtain ⟨hm,hk,he⟩ := h g hg hn ⟨_,hb⟩
  have hp := ha.finite hn hb
  have hq : (∫⁻ a, positiveIntensity Z K g a ∂P.prod du) ≠ ∞ := by rw [← he]; exact hp
  have ht : (fun p => (positiveJumps Z g p).toReal) =ᵐ[P] total Z g :=
    (ha.value hn hb).mono fun _ h => h.1
  have hi : (fun a => (positiveIntensity Z K g a).toReal) =ᵐ[P.prod du] intensity Z K g :=
    Eventually.of_forall (positive_density hg hn _ _)
  have hu := ae_lt_top' hk hq
  refine ⟨(integrable_toReal_of_lintegral_ne_top hm hp).congr ht,
    (integrable_toReal_of_lintegral_ne_top hk hq).congr hi,
    hu.mono fun _ hv => intensity_inner hg hn hv,?_⟩
  rw [← integral_congr_ae ht,← integral_congr_ae hi,integral_toReal hm (ae_lt_top' hm hp),
    integral_toReal hk hu,he]

#print axioms LevySystem.positive

end NonLocalLib.Application.H5Path
