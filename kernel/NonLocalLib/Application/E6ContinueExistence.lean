module

public import NonLocalLib.Application.E6ContinueRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Existence of strong solutions in both ranges of Theorem 8.3

For m = 1 we combine spatial localization with the dyadic second
difference argument. This gives an L¹ derivative estimate with a
non-sharp finite constant independent of the datum and time. For every
other exponent we use homogeneity. No assumptions on existence of a
solution, its sign, or regularity of a candidate derivative are used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Linear

open E6StepRows E6StepIteration E6TimePairing Module Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c t s h R K δ : ℝ}
    {J : Resolver μ} {T : Flow (bounded μ)}

theorem small_increment (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hT : BoundedFlow (jumps μ σ c) 1 J T) : ∃ δ > (0:ℝ), Small T δ := by
  obtain ⟨K,hK,hwin⟩ := windows μ hσ c
  obtain ⟨δ,hδ,hδ',hd⟩ := threshold μ hσ.1 hc hK
  refine ⟨δ,hδ,?_⟩
  intro t h ht hh hb f
  have hs := add_pos ht hh
  have hst : t+h ≤ 2*t := by
    linarith only [hb,mul_le_mul_of_nonneg_right hδ' ht.le]
  have hR := size_pos hK ht σ
  refine global hT hs ht hR ?_ f
  intro z u hu
  obtain ⟨ψ,hw⟩ := hwin _ hR z
  apply (hw.split _ _).trans
  have h₁ := center hσ hc hT ht hh hδ hb hK hd hw u
  have h₂ := tail hσ hc hT ht hs hst hK hw hu
  have h₃ := tail hσ hc hT ht ht (by linarith) hK hw hu
  linarith only [h₁,h₂,h₃]

theorem strong (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hT : BoundedFlow (jumps μ σ c) 1 J T)
    {f : Lp ℝ 1 μ} (hf : Admissible μ 1 σ f) :
    Strong μ (jumps μ σ c) 1 f (fun t => T.evolve t f) := by
  refine ⟨weak_solution hσ hc zero_lt_one hT hf,?_⟩
  obtain ⟨δ,hδ,hs⟩ := small_increment hσ hc hT
  intro a ha
  obtain ⟨_,_,h⟩ := fractional_strip hσ zero_lt_one hc hT hf ha
  exact ⟨2*‖f‖/(δ*a),h.regular zero_lt_one (fun _ ht _ hr => lipschitz hT hδ hs ha f ht hr)⟩

end Linear

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c m : ℝ}

-- claim: E6-t8-3@1
/-- De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
Theorem 8.3, PDF p. 27. The fractional form uses the jump measure with
coefficient c (half the singular-integral normalization). Specialize E to
Euclidean space and μ to Lebesgue measure. Above the critical exponent
all signed L¹ data are allowed. At and below it the additional p-moment
is required. The solution is L¹ continuous up to its initial trace, the
pressure gradient is locally L² in time, all compact C¹ spacetime tests
satisfy the weak identity, and the time derivative has a uniformly
L¹-bounded density on each positive-time ray. -/
theorem existence (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (f : Lp ℝ 1 μ) (hf : Admissible μ m σ f) :
    ∃ U, Strong μ (jumps μ σ c) m f U := by
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional μ hσ hc hm
  refine ⟨fun t => T.evolve t f,?_⟩
  by_cases h : m = 1
  · subst m
    exact Linear.strong hσ hc hT hf
  exact nonlinear_strong hσ hc hm h hT hf

#print axioms Linear.small_increment
#print axioms existence

end NonLocalLib.Application.E6Continue
