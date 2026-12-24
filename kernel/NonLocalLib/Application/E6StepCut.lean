module

public import NonLocalLib.Application.E6StepMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A bounded, signed level test for a resolvent

The test is zero exactly on the band |u| ≤ b. It takes the sign of
the datum above that band and is a bounded Lipschitz function of the
pressure. No regularity of the free boundary is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6StepCut
open Set MeasureTheory Filter Real E5Tests E6StepMoment E6Dissipation
open NonLocalLib.Kernel ImplicitFlow
open scoped ENNReal

variable {m b x y h B : ℝ}

def ramp (x : ℝ) := min (max x 0) 1
def cut (a x : ℝ) := ramp (x-a) - ramp (-x-a)
def response (m b x : ℝ) := cut (b^m) (pressure m x)

theorem ramp_range (x : ℝ) : ramp x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem ramp_nonpos (h : x ≤ 0) : ramp x = 0 := by
  rw [ramp,max_eq_right h,min_eq_left zero_le_one]

theorem ramp_pos (h : 0 < x) : 0 < ramp x :=
  lt_min (lt_max_of_lt_left h) zero_lt_one

theorem ramp_diff (x y : ℝ) : |ramp x-ramp y| ≤ |x-y| :=
  (min_bound _ _ _).trans (abs_max_sub_max_le_abs _ _ _)

theorem cut_diff (a x y : ℝ) : |cut a x - cut a y| ≤ 2*|x-y| := by
  rw [cut,cut,show ramp (x-a) - ramp (-x-a) - (ramp (y-a) - ramp (-y-a)) =
    (ramp (x-a)-ramp (y-a)) - (ramp (-x-a) - ramp (-y-a)) by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add (ramp_diff _ _) (ramp_diff _ _)).trans
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,neg_sub_neg,abs_sub_comm y x,two_mul]

theorem cut_monotone (a : ℝ) : Monotone (cut a) := by
  have h : Monotone ramp := fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl
  intro x y hxy
  exact sub_le_sub (h (by linarith : x-a ≤ y-a)) (h (by linarith : -y-a ≤ -x-a))

theorem cut_bound (a x : ℝ) : |cut a x| ≤ 1 := by
  rw [cut,abs_le]
  constructor <;> linarith only [(ramp_range (x-a)).1,(ramp_range (x-a)).2,
    (ramp_range (-x-a)).1,(ramp_range (-x-a)).2]

theorem cut_zero {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : cut a x = 0 ↔ |x| ≤ a := by
  rw [cut,sub_eq_zero,abs_le]
  constructor
  · intro he
    constructor
    · by_contra! hh
      have h₀ : x-a ≤ 0 := by linarith
      rw [ramp_nonpos h₀] at he
      exact (ramp_pos (show 0 < -x-a by linarith)).ne he
    by_contra! hh
    have h₀ : -x-a ≤ 0 := by linarith
    rw [ramp_nonpos h₀] at he
    exact (ramp_pos (sub_pos.mpr hh)).ne' he
  rintro ⟨hx,hy⟩
  rw [ramp_nonpos (sub_nonpos.mpr hy),ramp_nonpos (by linarith : -x-a ≤ 0)]

theorem response_zero (hm : 0 < m) (hb : 0 < b) (x : ℝ) :
    response m b x = 0 ↔ |x| ≤ b := by
  rw [response,cut_zero (rpow_nonneg hb.le _),size hm,rpow_le_rpow_iff (abs_nonneg _) hb.le hm]

theorem response_nonneg (m b x y : ℝ) :
    0 ≤ (pressure m x - pressure m y)*(response m b x-response m b y) := by
  rcases le_total (pressure m y) (pressure m x) with h|h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (cut_monotone _ h))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (cut_monotone _ h))

theorem response_gap (hm : 0 < m) (hb : 0 < b) (hx : b < |x|) (hy : |y| < b/2) :
    k m * b^m * |response m b x| ≤
      (pressure m x - pressure m y)*(response m b x-response m b y) := by
  have h := gap hm (show |y| < |x|/2 by linarith)
  have h₁ := (mul_le_mul_of_nonneg_left (rpow_le_rpow hb.le hx.le hm.le) (k_pos hm).le).trans h
  rw [← abs_of_nonneg (response_nonneg m b x y),abs_mul,
    (response_zero hm hb y).mpr (by linarith),sub_zero]
  exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)

theorem response_sign (hm : 0 < m) (hb : 0 < b) (x : ℝ) :
    b*|response m b x| ≤ x*response m b x := by
  by_cases he : response m b x = 0
  · simp [he]
  have hx : b < |x| := not_le.mp (mt (response_zero hm hb _).mpr he)
  have hz : response m b 0 = 0 := (response_zero hm hb _).mpr (by simpa using hb.le)
  have h₁ : Monotone (response m b) := (cut_monotone _).comp (pressure_strict hm).monotone
  have h₂ : 0 ≤ x*response m b x := by
    rcases le_total 0 x with h|h
    · exact mul_nonneg h (hz.symm.trans_le (h₁ h))
    exact mul_nonneg_of_nonpos_of_nonpos h ((h₁ h).trans_eq hz)
  rw [← abs_of_nonneg h₂,abs_mul]
  exact mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {u f : X → ℝ} {G : Energy κ}

theorem response_test (hs : E6Jump.Step μ κ m h u f G) (b : ℝ) :
    ∃ W, Test κ (response m b ∘ u) W := by
  have hc : Continuous (cut (b^m)) := by unfold cut ramp; fun_prop
  exact hs.power.compose _ hc 2 (by norm_num) (cut_diff _)
    ⟨1,fun x => by rw [Real.norm_eq_abs]; exact cut_bound _ _⟩

theorem response_int (hm : 0 < m) (hb : 0 < b)
    (hu : Measurable u) (hi : Integrable u μ) :
    Integrable (fun x => |response m b (u x)|) μ := by
  have hc : Measurable (fun x => |response m b (u x)|) := by
    unfold response pressure cut ramp
    fun_prop
  apply (hi.abs.div_const b).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_abs,le_div_iff₀ hb,mul_comm]
    apply (response_sign hm hb _).trans
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (cut_bound _ _)

#print axioms response_test
#print axioms response_int

end NonLocalLib.Application.E6StepCut
