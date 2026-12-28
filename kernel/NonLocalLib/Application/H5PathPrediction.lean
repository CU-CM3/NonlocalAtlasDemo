module

public import NonLocalLib.Application.H5PathConditioning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Countdown versus restart at a random physical time

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1716–1717.
DOI 10.1214/13-AOP905.
In the first branch of (A.1) the crossing point stays fixed.
In the other branch the raw strong Markov test supplies (A.5).
The horizon is random in absolute time, with fixed elapsed duration.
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

def response (T : Path X → ℝ) (d : ℝ) (f : Payoff X) (z : Path X × Path X) :=
  if T z.1 + d < (tip false (T z.1) z.1).2 then
    f (tip false (T z.1) z.1).1 ((tip false (T z.1) z.1).2 - (T z.1 + d))
  else lags false (T z.1 + d) f z.2

def predict (L : Family X) (T : Path X → ℝ) (d : ℝ) (f : Payoff X) (p : Path X) :=
  Function.uncurry (residual (start L false) (T p) (T p+d) f) (pair false (T p) p)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.answers (h : Regular p) (T : Path X → ℝ) (hd : 0 ≤ d) (f : Payoff X) :
    lags false (T p+d) f p = response T d f (p,future (run T p) p) := by
  rw [response]
  split
  · next hh =>
      change T p+d < (tip false (T p) p).2 at hh
      have he : epoch (T p+d) p = epoch (T p) p :=
        h.hit (le_add_of_nonneg_right hd) (by rw [← h.after,← show tip false (T p) p =
          sample false (epoch (T p) p) p from rfl]; exact hh.le)
      simp only [lags,pair,tip,he,Function.uncurry_apply_pair,Bool.false_eq_true,ite_false]
  unfold lags
  exact congrArg (Function.uncurry f)
    (h.keep_leading (h.mono (s:=T p) (le_add_of_nonneg_right hd))).symm

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.predicts (h : Canonical A L) (hp : Regular p)
    (T : Path X → ℝ) (d : ℝ) (f : Payoff X) :
    (∫ q, response T d f (p,q) ∂L (p (run T p))) = predict L T d f p := by
  have := (h.laws (p (run T p))).prob
  let y := p (run T p)
  have he : tip false (T p) p = y := hp.after _
  by_cases hc : T p+d < y.2
  · have hne : T p + d - T p < y.2 - T p := by linarith
    simp only [response,he,ite_eq_left hc,predict,pair,Bool.false_eq_true,ite_false,
      Function.uncurry_apply_pair,H5RoundTwo.residual,ite_eq_left hne,integral_const,probReal_univ,
      one_smul]
    rw [show y.2-T p-(T p+d-T p) = y.2-(T p+d) by linarith]
  have hne : ¬ T p + d - T p < y.2 - T p := by linarith
  simp only [response,he,ite_eq_right hc,predict,pair,Bool.false_eq_true,ite_false,
    Function.uncurry_apply_pair,H5RoundTwo.residual,ite_eq_right hne]
  rw [show T p + (y.2-T p) = y.2 by linarith]
  rfl

theorem Observed.response_meas (h : Observed F T m)
    (hf : Measurable (Function.uncurry f)) (d : ℝ) :
    @Measurable _ _ (m.prod Subtype.instMeasurableSpace) _ (response T d f) := by
  have ht := (h.time.comp (@measurable_fst _ _ m (Subtype.instMeasurableSpace : Info X))).add_const d
  have hz := h.state.comp (@measurable_fst _ _ m (Subtype.instMeasurableSpace : Info X))
  apply Measurable.ite (measurableSet_lt ht hz.snd)
  · exact hf.comp (hz.fst.prodMk (hz.snd.sub ht))
  exact hf.comp ((pair_meas false).comp (ht.prodMk measurable_snd))

theorem Observed.predict_meas (h : Observed F T m)
    (hc : Canonical A L) (hm : Measurable L)
    (hf : Measurable (Function.uncurry f)) (d : ℝ) :
    Measurable[m] (predict L T d f) := by
  have hr := h.state.snd.sub h.time
  have ht := h.time.add_const d
  unfold predict
  simp only [pair,Bool.false_eq_true,ite_false,Function.uncurry_apply_pair,H5RoundTwo.residual]
  apply Measurable.ite (measurableSet_lt (ht.sub h.time) hr)
  · exact hf.comp (h.state.fst.prodMk (hr.sub (ht.sub h.time)))
  exact (hc.measurable_start hm hf false).comp
    ((h.state.fst.prodMk (h.time.add hr)).prodMk ht)

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.predict_bound (h : Canonical A L)
    (hb : ∀ z, |Function.uncurry f z| ≤ C) (T : Path X → ℝ) (d : ℝ) (p : Path X) :
    |predict L T d f p| ≤ C := by
  unfold predict
  simp only [Function.uncurry,H5RoundTwo.residual]
  split
  · exact hb ((pair false (T p) p).1,(pair false (T p) p).2-(T p+d-T p))
  exact h.bound hb _ _ _ _

#print axioms Regular.answers

end NonLocalLib.Application.H5Path
