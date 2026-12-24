module

public import NonLocalLib.Application.F8Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F8 · A radial comparison profile

The ramp is constant on the two sides of a width ε annulus. Its
translation difference is supported in an enlarged annulus for short
translations, and in two balls for long translations.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F8Layer
open MeasureTheory Set Metric NonLocalLib.Application.F8Radial
open scoped ENNReal NNReal

variable {ε : ℝ} {E : Type*} [NormedAddCommGroup E]

def ramp (ε : ℝ) (x : E) : ℝ :=
  min (max (2 * ((‖x‖-1)/ε) - 1) (-1)) 1

theorem bound (ε : ℝ) (x : E) : ramp ε x ∈ Icc (-1) 1 :=
  ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

theorem inner (he : 0 < ε) {x : E} (hx : ‖x‖ ≤ 1) : ramp ε x = -1 := by
  have h : (‖x‖-1)/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he.le
  unfold ramp
  rw [max_eq_right (by linarith), min_eq_left (by norm_num)]

theorem outer (he : 0 < ε) {x : E} (hx : 1+ε ≤ ‖x‖) : ramp ε x = 1 := by
  have h : 1 ≤ (‖x‖-1)/ε := (le_div_iff₀ he).mpr (by linarith)
  exact min_eq_right ((by linarith : 1 ≤ 2*((‖x‖-1)/ε)-1).trans (le_max_left _ _))

theorem lip (he : 0 < ε) :
    LipschitzWith ⟨2/ε, by positivity⟩ (ramp ε : E → ℝ) := by
  have h : LipschitzWith ⟨2/ε, by positivity⟩
      (fun x : E => 2*((‖x‖-1)/ε)-1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, ← sub_div, abs_mul,
      abs_div, abs_of_pos he, abs_of_pos (by norm_num : (0:ℝ)<2)]
    change _ ≤ 2 / ε * dist x y
    rw [← mul_div_assoc, div_mul_eq_mul_div, dist_eq_norm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_norm_sub_norm_le x y) (by norm_num)) he.le
  exact (h.max_const _).min_const _

theorem difference (ε : ℝ) (x y : E) : (ramp ε x-ramp ε y)^2 ≤ 4 := by
  have h : |ramp ε x-ramp ε y| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [(bound ε x).1,(bound ε x).2,(bound ε y).1,(bound ε y).2]
  exact (sq_le_sq.mpr (h.trans_eq (abs_of_pos (by norm_num : (0:ℝ)<2)).symm)).trans_eq
    (by norm_num)

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def surface (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  (Module.finrank ℝ E : ℝ) * 3 ^ (Module.finrank ℝ E-1) * volume.real (ball (0:E) 1)

omit [Nontrivial E] in
theorem surface_nonneg : 0 ≤ surface E := by unfold surface; positivity

theorem shell {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    volume (ball (0:E) b \ ball 0 a) ≤ ENNReal.ofReal (surface E * (b-a)) := by
  let n := Module.finrank ℝ E
  have h₀ := ha.trans hab
  have h1 : b^n - a^n ≤ (b-a) * n * (3:ℝ)^(n-1) := by
    refine (le_abs_self _).trans ((abs_pow_sub_pow_le b a n).trans ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg ha, abs_of_nonneg h₀, max_eq_left hab]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hb _) (by positivity)
  have hfin : volume (ball (0:E) b \ ball 0 a) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne
  rw [← ofReal_measureReal hfin, measureReal_sdiff (ball_subset_ball hab) measurableSet_ball
    measure_ball_lt_top.ne, ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall volume _ h₀, Measure.addHaar_real_closedBall volume _ ha,
    ← sub_mul]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h1 measureReal_nonneg).trans_eq ?_)
  unfold surface n
  ring

omit [Nontrivial E] in
private theorem support {A : Set E} (z : E) (hA : MeasurableSet A)
    {B M : ℝ} (hB : 0 ≤ B) (hm : volume A ≤ ENNReal.ofReal M)
    (hb : ∀ x : E, (ramp ε x - ramp ε (x+z))^2 ≤ B)
    (hz : ∀ x ∉ A, ramp ε x = ramp ε (x+z)) :
    (∫⁻ x : E, ENNReal.ofReal ((ramp ε x-ramp ε (x+z))^2)) ≤ ENNReal.ofReal (B * M) := by
  rw [ENNReal.ofReal_mul hB]
  refine le_trans ?_ (mul_le_mul_right hm _)
  rw [← lintegral_indicator_const hA]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (hb x)
  simp [hx, hz x hx]

def constant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  12 * surface E + 8 * volume.real (ball (0:E) 2)

omit [Nontrivial E] in
theorem constant_nonneg : 0 ≤ constant E := by unfold constant surface; positivity

theorem translation (he : 0 < ε) (he' : ε ≤ 1) (z : E) :
    (∫⁻ x : E, ENNReal.ofReal ((ramp ε x-ramp ε (x+z))^2)) ≤
      ENNReal.ofReal (constant E * variation ε ‖z‖) := by
  have hS := surface_nonneg (E := E)
  have hL : 12 * surface E ≤ constant E := le_add_of_nonneg_right (by positivity)
  by_cases hd : ‖z‖ ≤ 1
  · let A := ball (0:E) (1+ε+‖z‖) \ ball 0 (1-‖z‖)
    have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    have hm : volume A ≤ ENNReal.ofReal (surface E * (ε + 2 * ‖z‖)) := by
      simpa only [A, show 1+ε+‖z‖-(1-‖z‖) = ε + 2 * ‖z‖ by ring] using
        shell (E := E) (a := 1-‖z‖) (b := 1+ε+‖z‖) (by linarith) (by linarith [norm_nonneg z])
          (by linarith)
    have hz : ∀ x ∉ A, ramp ε x = ramp ε (x+z) := by
      intro x hx
      by_cases hh : ‖x‖ < 1+ε+‖z‖
      · have ha : x ∈ ball (0:E) (1-‖z‖) := by
          by_contra h
          exact hx ⟨by simpa using hh,h⟩
        rw [mem_ball, dist_zero_right] at ha
        rw [inner he (by linarith [norm_nonneg z]), inner he (by linarith [norm_add_le x z])]
      rw [outer he (by linarith [norm_nonneg z]), outer he
        (by have h := norm_sub_norm_le x (-z); rw [norm_neg, sub_neg_eq_add] at h; linarith)]
    unfold variation
    split
    next h =>
      have hb : ∀ x : E, (ramp ε x-ramp ε (x+z))^2 ≤ (2/ε*‖z‖)^2 := by
        intro x
        have h₀ := (lip (E := E) he).dist_le_mul x (x+z)
        rw [Real.dist_eq, dist_self_add_right] at h₀
        exact sq_le_sq.mpr (h₀.trans (le_abs_self _))
      refine (support z hA (sq_nonneg _) hm hb hz).trans (ENNReal.ofReal_le_ofReal ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (by positivity))
      calc
        _ ≤ (2/ε*‖z‖)^2 * (surface E * (3*ε)) := by
          gcongr
          linarith
        _ = 12 * surface E * (‖z‖^2/ε) := by field_simp; ring
    next h =>
      refine (support z hA (by norm_num) hm
        (fun x => difference ε x (x+z)) hz).trans (ENNReal.ofReal_le_ofReal ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (norm_nonneg z))
      nlinarith [mul_nonneg hS (by linarith : 0 ≤ ‖z‖-ε)]
  have ha := he'.trans_lt (lt_of_not_ge hd)
  rw [variation, ite_eq_right ha.not_ge, ite_eq_right hd, mul_one]
  let A := ball (0:E) 2 ∪ ball (-z) 2
  have hm : volume A ≤ ENNReal.ofReal (2 * volume.real (ball (0:E) 2)) := by
    rw [two_mul, ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
      ofReal_measureReal measure_ball_lt_top.ne]
    refine (measure_union_le _ _).trans ?_
    rw [Measure.addHaar_ball_center volume (-z)]
  refine (support z (measurableSet_ball.union measurableSet_ball) (by norm_num) hm
    (fun x => difference ε x (x+z)) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    have hx₁ : x ∉ ball (0:E) 2 := fun h => hx (Or.inl h)
    have hx₂ : x ∉ ball (-z) 2 := fun h => hx (Or.inr h)
    rw [mem_ball, dist_zero_right] at hx₁
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hx₂
    rw [outer he (by linarith), outer he (by linarith)]
  unfold constant
  linarith

end NonLocalLib.Application.F8Layer
