module

public import NonLocalLib.Application.H5PathObservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Conditional law of the leading position and residual

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709 and 1715–1717.
DOI 10.1214/13-AOP905.
Evaluate at T+d for an arbitrary optional T, using the raw strong
Markov identity at the stopping time E(T) proved in Lemma A.1.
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

theorem Observed.integral (h : Observed F T m) (hc : Canonical A L)
    (hu : Usual F (L z)) (ha : MarkovTest F (L z) L) (hd : 0 ≤ d)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hB : MeasurableSet[m] B) :
    (∫ p in B, lags false (T p+d) f p ∂L z) =
      ∫ p in B, predict L T d f p ∂L z := by
  have hrs := hc.regular z
  have hs := hu.stops hrs (h.time.mono h.ambient le_rfl) h.optional
  have hg : ∃ C, ∀ y, |response T d f y| ≤ C := by
    refine ⟨C,?_⟩
    intro y
    rw [response]
    split
    · exact hb ((tip false (T y.1) y.1).1,(tip false (T y.1) y.1).2 - (T y.1 + d))
    exact hb _
  have he := ha (run T) hs m h.ambient (h.sees hu hrs) _ hB _
    (h.response_meas hf d) hg
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hrs] with p hp
    exact hp.answers _ hd _
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hrs] with p hp
  exact hc.predicts hp _ _ _

theorem Observed.condition (h : Observed F T m) (hc : Canonical A L)
    (hm : Measurable L) (hu : Usual F (L z)) (ha : MarkovTest F (L z) L)
    (hd : 0 ≤ d) (hf : Measurable (Function.uncurry f))
    (hb : ∀ z, |Function.uncurry f z| ≤ C) :
    (L z)[(fun p => lags false (T p+d) f p) | m] =ᵐ[L z] predict L T d f := by
  have := (hc.laws z).prob
  apply conditional_eq h.ambient
    (lags_integrable hf hb ((h.time.mono h.ambient le_rfl).add_const d) false)
    (h.predict_meas hc hm hf d) (hc.predict_bound hb T d)
  exact fun _ hB => h.integral hc hu ha hd hf hb hB

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.one (h : Canonical A L) (b : Bool) (s t : ℝ) (x : X) :
    start L b s t (fun _ _ => 1) x = 1 := by
  have := (h.laws (x,s)).prob
  simp [start,Function.uncurry]

#print axioms Observed.condition

end NonLocalLib.Application.H5Path
