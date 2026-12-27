module

public import NonLocalLib.Application.E4BoundEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Admissibility of the cutoff and its p-th power
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

theorem lower_power (hp : 1 < p) (z : ℝ) : |z|^(p-1) ≤ 1 + |z|^p := by
  rcases le_total |z| 1 with h|h
  · exact (rpow_le_one (abs_nonneg z) h (sub_nonneg.mpr hp.le)).trans
      (le_add_of_nonneg_right (by positivity))
  exact (rpow_le_rpow_of_exponent_le h (sub_le_self p zero_le_one)).trans
    (le_add_of_nonneg_left zero_le_one)

omit [BorelSpace E] in
theorem finite_ball (μ : Measure E) [μ.IsAddHaarMeasure] (o : E) (r : ℝ) :
    IsFiniteMeasure (μ.restrict (ball o r)) := ⟨by
  rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

theorem compact_class (hp : 1 < p) (hin : ball o r ⊆ Ω) (hΩ : Ω ⊆ Ω')
    (hv : Space (μ.restrict Ω') p a v) (hz : ∀ x ∉ ball o r, v x = 0) :
    ClassX μ Ω Ω' p a 0 v := by
  let _ := finite_ball μ o r
  have hm := hv.measurable
  have hi := (restrict_space hv (hin.trans hΩ)).finite
  have h₁ : Integrable (fun x => |v x|^(p-1)) (μ.restrict (ball o r)) := by
    refine ((integrable_const (1:ℝ)).add hi).mono_nonneg
      (show Measurable (fun x => |v x|^(p-1)) by fun_prop).aestronglyMeasurable
      (Eventually.of_forall (fun _ => by positivity)) ?_
    exact Eventually.of_forall fun x => lower_power hp (v x)
  have h₂ : Integrable (fun x => |v x|^(p-1)) μ := by
    apply ((integrable_indicator_iff measurableSet_ball).mpr h₁).congr
    filter_upwards with x
    by_cases hx : x ∈ ball o r
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,hz x hx,abs_zero,zero_rpow (sub_pos.mpr hp).ne']
  refine ⟨hv,⟨h₂.locallyIntegrable,?_⟩,?_⟩
  · have hmw : Measurable (weightAt p a v) := by unfold weightAt; fun_prop
    apply h₂.mono_nonneg hmw.aestronglyMeasurable
    · exact Eventually.of_forall fun _ => by unfold weightAt; positivity
    exact Eventually.of_forall fun _ => div_le_self (by positivity)
      (le_add_of_nonneg_right (by positivity))
  have hh : Ωᶜ ⊆ (ball o r)ᶜ := compl_subset_compl.mpr hin
  refine ae_mono (Measure.restrict_mono hh le_rfl) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
  exact hz x hx

theorem trial_space (hp : 0 < p) (ht : 0 ≤ t) (hg : 0 < g) (hL : 0 ≤ L)
    (hc : ∀ x y, |φ x-φ y| ≤ L * min (‖x-y‖/g) 1)
    (hφ : Cut (ball o r) φ M) (hu : Space (μ.restrict Ω') p (dim E+σ) u)
    (hgain : Integrable (gain p (dim E+σ)) μ) :
    Space (μ.restrict Ω') p (dim E+σ) (product (above u t) φ) := by
  have hf : μ.restrict Ω' (ball o r) ≠ ⊤ :=
    ne_of_lt ((Measure.restrict_le_self (s := Ω') (μ := μ) (ball o r)).trans_lt
      measure_ball_lt_top)
  exact product_space hp measurableSet_ball hf hu (shift_both hu.measurable t).1 hφ
    (cutoff_error hp ht le_rfl hg hL hc hφ.meas hu hgain).1

theorem test_space (hp : 1 < p) (ht : 0 ≤ t) (hg : 0 < g)
    (hc : Ramp o r g φ) (hu : Space (μ.restrict Ω') p (dim E+σ) u)
    (hgain : Integrable (gain p (dim E+σ)) μ) :
    Space (μ.restrict Ω') p (dim E+σ) (product (above u t) φ) ∧
    Space (μ.restrict Ω') p (dim E+σ) (multiplier p (above u t) φ) := by
  have hp' := zero_lt_one.trans hp
  refine ⟨trial_space hp' ht hg zero_le_one (by simpa using hc.control) hc.cut hu hgain,
    trial_space hp' ht hg hp'.le ?_ (hc.cut.power hp) hu hgain⟩
  intro x y
  have h := power_gap hp (hc.pos x) (hc.pos y) (hc.top x) (hc.top y)
  rw [one_rpow,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hc.control x y) hp'.le)

#print axioms test_space

end NonLocalLib.Application.E4.Bound
