module

public import NonLocalLib.Application.H5PathSingleJump
public import NonLocalLib.Application.H5PathQuasi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Positivity

/-!
# H5 · No simultaneous space jump at a zero-age crossing

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705 and 1715–1718.
DOI 10.1214/13-AOP905.
Use the raw quasi-left continuity along E(t−ε) increasing to E(t).
Where the age is zero, these operational times are strictly earlier
unless E(t) itself is zero.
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

omit [ProperSpace X] [BorelSpace X] in
theorem Usual.epoch_stops (hu : Usual F P) (ha : Adapted F)
    (hr : ∀ᵐ p ∂P, Regular p) (t : ℝ) : Stopping F (epoch (X:=X) t) := by
  have hep : Measurable (epoch (X:=X) t) :=
    epoch_meas.comp (measurable_const.prodMk measurable_id)
  intro u
  apply hu.null _ _ _ (measurableSet_le (f:=fun _ => t) measurable_const (ha u).snd)
    (measurableSet_le hep measurable_const)
  filter_upwards [hr] with p hp
  exact hp.epoch_le.symm

def prior (t : ℝ) (n : ℕ) := t - 1/((n:ℝ)+1)

theorem prior_lt (t : ℝ) (n : ℕ) : prior t n < t :=
  sub_lt_self _ (by positivity)

theorem prior_mono (t : ℝ) : Monotone (prior t) := by
  intro i j h
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) 1)) _

theorem prior_lim (t : ℝ) : Tendsto (prior t) atTop (𝓝 t) := by
  unfold prior
  simpa only [sub_zero] using!
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub t

omit [ProperSpace X] [BorelSpace X] in
theorem Quasi.no_jump (h : Quasi F P) (hu : Usual F P) (ha : Adapted F)
    (hr : ∀ᵐ p ∂P, Regular p) (t : ℝ) :
    ∀ᵐ p ∂P, t ≤ (tip true t p).2 → p (epoch t p) = tip true t p := by
  have he := h (fun n => epoch (prior t n)) (epoch t)
    (fun _ => hu.epoch_stops ha hr _) (hu.epoch_stops ha hr _)
    (by
      filter_upwards [hr] with p hp
      exact ⟨fun _ _ h' => hp.mono (prior_mono t h'),
        hp.toClock.continuous.continuousAt.tendsto.comp (prior_lim t)⟩)
  filter_upwards [hr,he] with p hp hq
  intro ht
  rcases eq_zero_or_pos (epoch t p) with hh|hh
  · rw [tip,hh,sample_zero]
  have ht' : Tendsto (fun n => epoch (prior t n) p) atTop (𝓝[<] (epoch t p)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hp.toClock.continuous.continuousAt.tendsto.comp (prior_lim t),
        Eventually.of_forall fun n => hp.earlier ((prior_lt t n).trans_le ht) hh⟩
  exact tendsto_nhds_unique hq ((hp.before hh).comp ht')

#print axioms Quasi.no_jump

end NonLocalLib.Application.H5Path
