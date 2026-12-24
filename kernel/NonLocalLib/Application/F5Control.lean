module

public import NonLocalLib.Application.F5Ends
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# F5 · local finiteness and comparison on boxes

A ball of radius at least one supplies a finite competitor at every
bounded scale. The box inequalities are obtained without assuming any
extension representation or any regularity of the two phases.
-/

namespace NonLocalLib.Application.F5Control
open MeasureTheory Set Filter Topology Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Vertical
open NonLocalLib.Application.F5Marginal NonLocalLib.Application.F5Layer NonLocalLib.Application.F5Stability
open scoped ENNReal Classical

variable {n : ℕ} [NeZero n] {s L r : ℝ} {B E F : Set (Space n)}
local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)
local notation "vol" => (volume : Measure R)

def minimizes (s : ℝ) (E : Set R) :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → optimal s B E

def boxMin (s : ℝ) (E : Set R) :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → ∀ L : ℝ, 0 < L →
    ∀ C, MeasurableSet C → (∀ p ∉ box B L, p ∈ C ↔ p.1 ∈ E) →
      perimeterUp s B L (column E) ≤ perimeterUp s B L C

theorem finite_ball (hs : 0 < s) (h₁ : s < 1) (hr : 1 ≤ r) :
    perimeter s (ball (0:R) r) (ball 0 r) ≠ ∞ := by
  let D := ball (0:R) r
  let V := (vol).real D
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  have hp : 0 < r := zero_lt_one.trans_le hr
  refine finite_perimeter hs h₁ measurableSet_ball
    (mul_nonneg (Nat.cast_nonneg n) hv) hv fun z => ?_
  split
  next hz =>
    let A := ball (0:R) (r-‖z‖)
    have hA : A ⊆ D := ball_subset_ball (sub_le_self _ (norm_nonneg z))
    have hD : lost D z ⊆ D \ A := by
      rintro x ⟨hx,hn⟩
      refine ⟨hx,fun h => hn ?_⟩
      have hx' : ‖x‖ < r - ‖z‖ := by simpa [A] using h
      change x+z ∈ ball (0:R) r
      rw [mem_ball, dist_zero_right]
      linarith [norm_add_le x z]
    let q := ‖z‖/r
    have hq : 0 ≤ q := by unfold q; positivity
    have hq' : q ≤ 1 := (div_le_one hp).mpr (hz.trans hr)
    have hq'' : q ≤ ‖z‖ := div_le_self (norm_nonneg _) hr
    have hvol (a : ℝ) (ha : 0 ≤ a) :
        (vol).real (ball (0:R) a) = a^n * (vol).real (ball 0 1) := by
      unfold Measure.real
      rw [(vol).addHaar_ball 0 ha, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg ha _)]
      simp [Space]
    have he : (vol).real A = (1-q)^n * V := by
      unfold A V D
      rw [hvol r hp.le,hvol (r-‖z‖) (sub_nonneg.mpr (hz.trans hr)),← mul_assoc,
        ← mul_pow,sub_mul,one_mul,show q*r = ‖z‖ from div_mul_cancel₀ _ hp.ne']
    refine (measure_mono hD).trans ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono sdiff_subset)) (by positivity)]
    change (vol).real (D \ A) ≤ _
    rw [measureReal_sdiff hA measurableSet_ball measure_ball_lt_top.ne,he]
    change V - _ ≤ _
    have ha := one_add_mul_le_pow (show -2 ≤ -q by linarith) n
    rw [← sub_eq_add_neg] at ha
    linarith only [mul_le_mul_of_nonneg_right ha hv,
      mul_le_mul_of_nonneg_left hq'' (mul_nonneg (Nat.cast_nonneg n) hv)]
  refine (measure_mono (show lost D z ⊆ D from fun _ h => h.1)).trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le measure_ball_lt_top.ne (by positivity)]
  change V ≤ _
  linarith

omit [NeZero n] in
theorem subset (s : ℝ) {D : Set R} (hD : B ⊆ D) (E : Set R) :
    perimeter s B E ≤ perimeter s D E := by
  refine lintegral_mono fun p => ?_
  by_cases h : p.1 ∈ B ∨ p.2 ∈ B
  · have h' := h.imp (fun h => hD h) (fun h => hD h)
    simp [pairs,indicator,h,h']
  simp [pairs,indicator,h]

omit [NeZero n] in
theorem outside (s : ℝ) (B E : Set R) :
    perimeter s B (E \ B) ≤ perimeter s B B := by
  unfold perimeter
  rw [← lintegral_prod_swap (pairs s B B)]
  refine lintegral_mono fun p => ?_
  by_cases hx : p.1 ∈ B
  · simp [pairs,indicator,hx]
  by_cases hy : p.2 ∈ B
  · by_cases he : p.1 ∈ E <;> simp [pairs,indicator,hx,hy,he,norm_sub_rev p.2 p.1]
  simp [pairs,indicator,hx,hy]

theorem finite (hs : 0 < s) (h₁ : s < 1) (he : MeasurableSet E)
    (h : minimizes s E) (hB : Bornology.IsBounded B) : perimeter s B E ≠ ∞ := by
  obtain ⟨r,hr⟩ := hB.subset_ball 0
  let D := ball (0:R) (max 1 r)
  have hd : MeasurableSet D := measurableSet_ball
  have he' : perimeter s D E ≤ perimeter s D (E \ D) :=
    h D hd isBounded_ball _ (he.inter hd.compl) (fun _ hx => by simp [hx])
  exact ne_top_of_le_ne_top (finite_ball hs h₁ (le_max_left 1 r))
    ((subset s (hr.trans (ball_subset_ball (le_max_right 1 r))) E).trans
      (he'.trans (outside s D E)))

theorem boxes (hs : 0 < s) (h₁ : s < 1) (he : MeasurableSet E)
    (h : minimizes s E) : boxMin s E :=
  fun B hb hB _ hl _ hc ext => forward hs hl hb he hc ext
    (finite hs h₁ he h hB) (h B hb hB)

theorem base (hs : 0 < s) (h₁ : s < 1) (he : MeasurableSet E)
    (h : boxMin s E) : minimizes s E := by
  intro B hb hB F hf ext
  have hi : ∀ᶠ L : ℝ in atTop, mass n s * perimeter s B E ≤
      mass n s * perimeter s B F + moment n s *
        (ENNReal.ofReal (1/L) * ∫⁻ p, error s L B p ∂ν) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
    have H := (between hs hl B E).1.trans
      ((h B hb hB L hl _ (trial_meas L he hf) (trial_out L ext)).trans (trial_bound hs hl hb he hf))
    have ha (A : Set R) : ENNReal.ofReal (1/L) *
        (mass n s * (ENNReal.ofReal L * perimeter s B A)) = mass n s * perimeter s B A := by
      rw [mul_left_comm,← mul_assoc (ENNReal.ofReal (1/L)),← ENNReal.ofReal_mul (by positivity),
        div_mul_cancel₀ _ hl.ne',ENNReal.ofReal_one,one_mul]
    have H' := mul_le_mul_right H (ENNReal.ofReal (1/L))
    rw [mul_add,ha,ha,mul_left_comm (ENNReal.ofReal (1/L)) (moment n s)] at H'
    exact H'
  have hm := ENNReal.Tendsto.mul (tendsto_const_nhds (x := moment n s))
    (Or.inr ENNReal.zero_ne_top) (F5Ends.limit hs h₁ hb hB) (Or.inr (moment_finite hs))
  rw [mul_zero] at hm
  have H := ge_of_tendsto (tendsto_const_nhds.add hm) hi
  rw [add_zero] at H
  exact (ENNReal.mul_le_mul_iff_right (mass_pos n s).ne' (mass_finite n hs)).mp H

end NonLocalLib.Application.F5Control
