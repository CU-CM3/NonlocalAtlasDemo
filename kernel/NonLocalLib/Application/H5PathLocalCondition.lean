module

public import NonLocalLib.Application.H5PathCompletionTest
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Equality of conditional expectations on a common trace

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
When two conditioning fields have the same trace on a given event, the conditional expectations of two integrable functions agreeing there also agree on that event.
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

section
variable {Ω : Type*} {m n : MeasurableSpace Ω} [a : MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} {D : Set Ω}

theorem local_condition [IsFiniteMeasure μ] (hm : m ≤ n) (hn : n ≤ a)
    (hd : MeasurableSet[m] D)
    (hc : ∀ B, MeasurableSet[n] B → MeasurableSet[m] (B ∩ D))
    (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ p ∈ D, f p = g p) :
    ∀ᵐ p ∂μ, p ∈ D → μ[f | m] p = μ[g | n] p := by
  have h₀ := hm.trans hn
  have hd' := h₀ _ hd
  have h₁ : D.indicator (μ[f | m]) =ᵐ[μ] μ[D.indicator g | n] := by
    have hi : Integrable (D.indicator (μ[f | m])) μ :=
      integrable_condExp.indicator hd'
    have hs : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
    refine ae_eq_condExp_of_forall_setIntegral_eq hn (hg.indicator hd')
      (fun _ _ _ => hi.integrableOn) ?_ ((hs.mono hm).indicator (hm _ hd)).aestronglyMeasurable
    intro B hb _
    rw [setIntegral_indicator hd',setIntegral_indicator hd',setIntegral_condExp h₀ hf (hc B hb)]
    exact setIntegral_congr_ae (h₀ _ (hc B hb)) (Eventually.of_forall fun p hp => he p hp.2)
  have h₂ := h₁.trans (condExp_indicator hg (hm _ hd))
  filter_upwards [h₂] with p hp hD
  simpa only [indicator_of_mem hD] using hp
end

#print axioms local_condition

end NonLocalLib.Application.H5Path
