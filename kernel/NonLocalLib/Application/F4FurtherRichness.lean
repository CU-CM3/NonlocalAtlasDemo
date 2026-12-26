module

public import NonLocalLib.Application.F4FurtherTested
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, many low-surplus points in every small ball in the annulus

Both the localization and the later comparison of contact parameters
require a good point in a prescribed direction. A measure estimate for
every admissible small ball provides those points simultaneously.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel.Fractional

variable {a b p σ s δ R c r L : ℝ} {x y w : Space n} {u : Space n → ℝ}

def mass (n : ℕ) := (1/64:ℝ)^n * V n / 2

theorem mass_pos (n : ℕ) : 0 < mass n := by
  have hv := V_pos n
  unfold mass
  positivity

def near (p L : ℝ) (u : X → ℝ) (x y : X) (c r : ℝ) :=
  {z | errorCost p x z + (u (x+z) - slide p y c (x+z)) ≤ L*G p x*p*r^2}

def Rich (p L : ℝ) (u : X → ℝ) (x y : X) (c r : ℝ) :=
  ∀ w, ball w (r/64) ⊆ ringAt n r →
    mass n * r^n ≤ volume.real (ball w (r/64) ∩ near p L u x y c r)

theorem near_meas (hu : Datum u) : MeasurableSet (near p L u x y c r) := by
  have he : Measurable (errorCost p x) := by unfold errorCost; fun_prop
  have hi := (hu.shift x).meas
  have hj := ((slide_smooth p y c).continuous.comp
    ((continuous_const (y := x)).add continuous_id)).measurable
  exact measurableSet_le (he.add (hi.sub hj)) measurable_const

theorem lower_power {z : X} (hs : 0 < σ) (hz : z ∈ ringAt n r) :
    r^(-(n:ℝ)-σ) ≤ weight σ z := by
  have hh : r/16 ≤ ‖z‖ := by simpa using hz.2
  have hh' : ‖z‖ < r := by simpa using hz.1
  rw [weight,show finrank ℝ X = n from finrank_euclideanSpace_fin]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hh'.le (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem power_cancel (n : ℕ) (hr : 0 < r) (a L G p σ : ℝ) :
    (r^(-(n:ℝ)-σ) * a * (L*G*p*r^2)) * (mass n * r^n) =
      (a*L*mass n) * G*p*r^(2-σ) := by
  have hq : r^(-(n:ℝ)-σ)*r^2*r^n = r^(2-σ) := by
    rw [← Real.rpow_two,← Real.rpow_natCast,← Real.rpow_add hr,← Real.rpow_add hr]
    ring_nf
  rw [← hq]
  ring

theorem deficit_small {H : X → ℝ} (hr : 0 < r) (hi : Integrable H) (hz : ∀ z, 0 ≤ H z)
    {D : ℝ} (hD : 0 < D) (hb : (∫ z in ringAt n r, H z) ≤ D * (mass n * r^n))
    {S : Set X} (hm : MeasurableSet S) (hw : ball w (r/64) ⊆ ringAt n r)
    (hs : ∀ z ∈ ball w (r/64) \ S, D ≤ H z) :
    mass n * r^n ≤ volume.real (ball w (r/64) ∩ S) := by
  let E := ball w (r/64) \ S
  have hE : MeasurableSet E := measurableSet_ball.diff hm
  have hf : vol E ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_ball_ne_top
  have hrm : MeasurableSet (ringAt n r) := measurableSet_ball.diff measurableSet_ball
  have hh : (∫ _z in E, D) ≤ ∫ z in ringAt n r, H z := by
    rw [← integral_indicator hE,← integral_indicator hrm]
    refine integral_mono ((integrableOn_const hf).integrable_indicator hE)
      (hi.indicator hrm) (fun z => ?_)
    by_cases h : z ∈ E
    · rw [indicator_of_mem h,indicator_of_mem (hw h.1)]
      exact hs _ h
    rw [indicator_of_notMem h]
    exact indicator_nonneg (fun w _ => hz w) z
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
  have hse := (mul_le_mul_iff_right₀ hD).mp (hh.trans hb)
  have he : E = ball w (r/64) \ (ball w (r/64) ∩ S) := by ext; simp [E]
  rw [he,measureReal_sdiff inter_subset_left (measurableSet_ball.inter hm)
    measure_ball_ne_top,ball_mass _ (by positivity),show r/64 = (1/64:ℝ)*r by ring,mul_pow] at hse
  rw [show r/64 = (1/64:ℝ)*r by ring]
  unfold mass at *
  linarith

theorem Contact.cost_of_bad (h : Contact p u y c x) (hu : ∀ z, 0 ≤ u z)
    (ha : 0 < a) (hab : a ≤ b) (hσ : 0 < σ) (hp : 1 ≤ p)
    (hR : 2*p*R^2 = 1) (hr : r ∈ Ioc 0 R) (hδ : δ ∈ Ioc 0 (r/16))
    (hl : 0 < L) {z : X} (hz : z ∈ ringAt n r) (hz' : z ∉ near p L u x y c r) :
    r^(-(n:ℝ)-σ) * a * (L*G p x*p*r^2) ≤ excess a b σ p R u x y c δ z := by
  have hp' : 0 < p := by linarith
  have hg := G_pos p x
  have hnear : ‖z‖ < r := by simpa using hz.1
  have hfar : r/16 ≤ ‖z‖ := by simpa using hz.2
  have hcost : L*G p x*p*r^2 ≤ errorCost p x z + gap p u x y c δ z := by
    unfold gap
    rw [ite_eq_right (not_lt.mpr (hδ.2.trans hfar))]
    exact (lt_of_not_ge hz').le
  refine le_trans ?_ (h.inner_control hu ha hab hp hR hδ.1 (hnear.le.trans hr.2))
  exact mul_le_mul (mul_le_mul_of_nonneg_right (lower_power hσ hz) ha.le)
    hcost (by positivity) (mul_nonneg (weight_nonneg _ _) ha.le)

theorem Contact.rich_scale [NeZero n] (h : Contact p u y c x)
    (hu : Supersolution a b σ 1 12 u) (ha : 0 < a) (hab : a ≤ b)
    (hs : 0 < s) (hσ : s ≤ σ) (hσ' : σ < 2) (hp : 1 ≤ p)
    (hR : 0 < R) (hR' : R ≤ 1) (hrel : 2*p*R^2 = 1)
    (hl : 0 < L) (hl' : 32*budget n b s ≤ a*L*mass n) :
    ∃ r ∈ Ioc 0 R, Rich p L u x y c r := by
  obtain ⟨r,hr,δ,hδ,hi,hz,hb⟩ := h.good_scale hu ha hab hs hσ hσ' hp hR hR' hrel
  refine ⟨r,hr,?_⟩
  intro w hw
  have hr' := hr.1
  have hg := G_pos p x
  have hp' : 0 < p := by linarith
  refine deficit_small hr' hi hz
    (D := r^(-(n:ℝ)-σ) * a * (L*G p x*p*r^2)) (by positivity) ?_ (near_meas hu.data) hw
    (fun _ hh => h.cost_of_bad hu.nonneg ha hab (hs.trans_le hσ) hp hrel hr hδ hl
      (hw hh.1) hh.2)
  rw [power_cancel n hr']
  refine hb.trans ?_
  linarith [mul_le_mul_of_nonneg_right hl' (show 0 ≤ G p x*p*r^(2-σ) by positivity)]

#print axioms Contact.rich_scale

end NonLocalLib.Application.F4.Weak
