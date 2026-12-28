module

public import NonLocalLib.Application.H5PathTransitionAge
public import NonLocalLib.Application.H5PathStartwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Two stages of prediction for the lagging pair

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1720–1721.
DOI 10.1214/13-AOP905.
First reveal the post-crossing state by conditioning at E(s). The
reward becomes a function of the pre-jump state and the mark. At
H(s) = t the left limit still belongs to the old interval.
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

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

def askAge (s t : ℝ) (f : Payoff X) (w : Path X × Path X) :=
  if (tip false s w.1).2 < t then lags true t f w.2 else
    f (tip true s w.1).1 (t-(tip true s w.1).2)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.age_now (hp : Regular p) (hst : s ≤ t) (f : Payoff X) :
    lags true t f p = askAge s t f (p,future (epoch s p) p) := by
  rw [askAge]
  split
  · next h =>
      have h' : (p (epoch s p)).2 < t := by rw [← hp.after]; exact h
      have hlt := lt_of_not_ge (mt (hp.epoch_le (u:=epoch s p) (t:=t)).mp h'.not_ge)
      exact congrArg (Function.uncurry f) (hp.keep_lagging hlt).symm
  next h =>
    have ht : t ≤ (p (epoch s p)).2 := by rw [← hp.after]; exact le_of_not_gt h
    have he := hp.hit hst ht
    simp only [lags,pair,tip,he,Function.uncurry_apply_pair,ite_true]

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.age_after (h : Canonical A L) (hp : Regular p)
    (s t : ℝ) (f : Payoff X) :
    (∫ q, askAge s t f (p,q) ∂L (p (epoch s p))) = atJump s (jumpPay L t f) p := by
  have := (h.laws (p (epoch s p))).prob
  have e₁ : tip false s p = p (epoch s p) := hp.after _
  have e₂ : tip true s p + increment (epoch s p) p = p (epoch s p) := by
    rw [increment,tip,add_comm,sub_add_cancel]
  have hs := congrArg Prod.fst e₂
  have ht := congrArg Prod.snd e₂
  rw [Prod.fst_add] at hs
  rw [Prod.snd_add] at ht
  by_cases he : (p (epoch s p)).2 < t
  · simp only [askAge,e₁,ite_eq_left he,atJump,jumpPay,hs,ht]
    rfl
  simp only [askAge,e₁,ite_eq_right he,atJump,jumpPay,hs,ht,integral_const,
    probReal_univ,one_smul]

theorem Usual.ask_meas (hu : Usual F P) (ha : Adapted F)
    (hr : ∀ᵐ p ∂P, Regular p) (hf : Measurable (Function.uncurry f))
    (s t : ℝ) (hs : Stopping F (epoch s)) :
    @Measurable _ _ ((stopped F (epoch s) hs).prod Subtype.instMeasurableSpace) _ (askAge s t f) := by
  have h₁ : Measurable[stopped F (epoch s) hs] (tip true s) :=
    (ha.before_meas (epoch s)).mono (hu.before_stop hs) le_rfl
  have he : Measurable (epoch (X:=X) s) :=
    epoch_meas.comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable[stopped F (epoch s) hs] (tip false s) :=
    fun _ hB => ⟨(sample_meas false).comp (he.prodMk measurable_id) hB,
      hu.sampled ha hr hs he hB⟩
  have hπ := @measurable_fst (Path X) (Path X) (stopped F (epoch s) hs) Subtype.instMeasurableSpace
  apply Measurable.ite (measurableSet_lt (h₂.comp hπ).snd measurable_const)
  · exact (hf.comp (pair_at true t)).comp measurable_snd
  exact hf.comp ((h₁.comp hπ).fst.prodMk (measurable_const.sub (h₁.comp hπ).snd))

variable {J : X × ℝ → Flow X}

theorem Startwise.first_age (h : Startwise L J) (hc : Canonical A L)
    (hst : s ≤ t) (hf : Measurable (Function.uncurry f))
    (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hB : MeasurableSet[early (J z) (epoch s)] B) :
    (∫ p in B, lags true t f p ∂L z) =
      ∫ p in B, atJump s (jumpPay L t f) p ∂L z := by
  have hu := h.usual z
  have hr := hc.regular z
  have hs := hu.epoch_stops (h.adapted z) hr s
  have hm : ∃ C, ∀ y, |askAge s t f y| ≤ C := by
    refine ⟨C,fun y => ?_⟩
    rw [askAge]
    split
    · exact hb _
    exact hb ((tip true s y.1).1,t-(tip true s y.1).2)
  have he := h.raw z _ hs (stopped (J z) (epoch s) hs) (fun _ h => h.1)
    (fun _ h => h.2) B (hu.before_stop hs _ hB) _
    (hu.ask_meas (h.adapted z) hr hf s t hs) hm
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hr] with p hp
    exact hp.age_now hst f
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hr] with p hp
  exact hc.age_after hp s t f

#print axioms Startwise.first_age

end NonLocalLib.Application.H5Path
