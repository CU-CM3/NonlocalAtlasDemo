module

public import NonLocalLib.Application.E6ContinueCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The convex approximation of the distance to a fixed state

Use the primitive in the state variable of the clipped pressure
difference. Its slope is bounded by one and is monotone. This provides
the correct energy test even when the state itself has no known time
derivative.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Entropy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m δ r : ℝ}

open E6Dissipation

def sign (δ x : ℝ) := clip 1 (x/δ)

theorem sign_formula (δ x : ℝ) : sign δ x = min (max (x/δ) (-1)) 1 := by
  simp only [sign,clip,Nat.cast_one]

theorem sign_bound (δ x : ℝ) : |sign δ x| ≤ 1 := by
  rw [sign_formula,abs_le]
  exact ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩

theorem sign_zero (δ : ℝ) : sign δ 0 = 0 := by
  rw [sign_formula,zero_div,max_eq_left (by norm_num),min_eq_left zero_le_one]

theorem sign_mono (hδ : 0 < δ) : Monotone (sign δ) := by
  intro x y hxy
  rw [sign_formula,sign_formula]
  exact min_le_min (max_le_max (div_le_div_of_nonneg_right hxy hδ.le) le_rfl) le_rfl

theorem sign_cts (δ : ℝ) : Continuous (sign δ) := by
  unfold sign clip
  fun_prop

theorem sign_lip (hδ : 0 < δ) (x y : ℝ) :
    |sign δ x-sign δ y| ≤ δ⁻¹ * |x-y| := by
  apply (clip_diff 1 (x/δ) (y/δ)).trans
  rw [← sub_div,abs_div,abs_of_pos hδ,div_eq_inv_mul]

theorem sign_sq (hδ : 0 < δ) (x y : ℝ) :
    δ*(sign δ x-sign δ y)^2 ≤ (x-y)*(sign δ x-sign δ y) := by
  have h (a b : ℝ) (hab : b ≤ a) :
      δ*(sign δ a-sign δ b)^2 ≤ (a-b)*(sign δ a-sign δ b) := by
    have h₀ := sub_nonneg.mpr (sign_mono hδ hab)
    have h₁ := sign_lip hδ a b
    rw [abs_of_nonneg h₀,abs_of_nonneg (sub_nonneg.mpr hab),le_inv_mul_iff₀ hδ] at h₁
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ h₀
  rcases le_total y x with h'|h'
  · exact h _ _ h'
  linarith only [h y x h']

def slope (m δ v u : ℝ) := sign δ (pressure m u - pressure m v)
def value (m δ v u : ℝ) := ∫ t in v..u, slope m δ v t

theorem slope_cts (hm : 0 < m) (δ v : ℝ) : Continuous (slope m δ v) :=
  (sign_cts δ).comp ((pcontinuous hm).sub continuous_const)

theorem slope_mono (hm : 0 < m) (hδ : 0 < δ) (v : ℝ) : Monotone (slope m δ v) :=
  fun _ _ h => sign_mono hδ (sub_le_sub ((pressure_strict hm).monotone h) le_rfl)

theorem slope_bound (m δ v u : ℝ) : ‖slope m δ v u‖ ≤ 1 :=
  (Real.norm_eq_abs _).trans_le (sign_bound _ _)

theorem change (hm : 0 < m) (δ v u y : ℝ) :
    value m δ v u - value m δ v y = ∫ t in y..u, slope m δ v t := by
  unfold value
  have hi := (slope_cts hm δ v).intervalIntegrable (μ := volume)
  linarith only [intervalIntegral.integral_add_adjacent_intervals (hi v y) (hi y u)]

theorem value_lip (hm : 0 < m) (δ v u y : ℝ) :
    |value m δ v u-value m δ v y| ≤ |u-y| := by
  rw [change hm,← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t _ => slope_bound _ _ _ t)).trans_eq (one_mul _)

theorem value_zero (m δ v : ℝ) : value m δ v v = 0 := by simp [value]

theorem support (hm : 0 < m) (hδ : 0 < δ) (v u y : ℝ) :
    value m δ v u-value m δ v y ≤ (u-y)*slope m δ v u := by
  rw [change hm]
  have hi := (slope_cts hm δ v).intervalIntegrable (μ := volume)
  have hc := (continuous_const (y := slope m δ v u)).intervalIntegrable (μ := volume)
  rcases le_total y u with h|h
  · have he := intervalIntegral.integral_mono_on h (hi y u) (hc y u)
      (fun _ ht => slope_mono hm hδ v ht.2)
    rwa [intervalIntegral.integral_const,smul_eq_mul] at he
  have he := intervalIntegral.integral_mono_on h (hc u y) (hi u y)
    (fun _ ht => slope_mono hm hδ v ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  rw [intervalIntegral.integral_symm]
  linarith only [he]

theorem value_limit (hm : 0 < m) (v u : ℝ) :
    Tendsto (fun n => value m (ε n) v u) atTop (𝓝 |u-v|) := by
  let d := if v ≤ u then (1:ℝ) else -1
  have he : (∫ _t : ℝ in v..u, d) = |u-v| := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    unfold d
    split_ifs with h
    · rw [mul_one,abs_of_nonneg (sub_nonneg.mpr h)]
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)),mul_neg,mul_one]
  rw [← he]
  unfold value
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun n => (slope_cts hm (ε n) v).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun t _ => slope_bound _ _ _ t)
    intervalIntegrable_const
  filter_upwards [(countable_singleton v).ae_notMem volume] with t ht ht'
  apply tendsto_const_nhds.congr'
  change ∀ᶠ n in atTop, d = sign (ε n) (pressure m t-pressure m v)
  rcases le_total v u with h|h
  · rw [uIoc_of_le h] at ht'
    have hx := sub_pos.mpr (pressure_strict hm ht'.1)
    filter_upwards [ε_lim.eventually (gt_mem_nhds hx)] with n hn
    have hh : 1 ≤ (pressure m t-pressure m v)/ε n :=
      (one_le_div (ε_pos n)).mpr hn.le
    rw [sign_formula,min_eq_right (hh.trans (le_max_left _ _)),show d = 1 from ite_eq_left h]
  rw [uIoc_of_ge h] at ht'
  have hx := sub_pos.mpr (pressure_strict hm (ht'.2.lt_of_ne ht))
  filter_upwards [ε_lim.eventually (gt_mem_nhds hx)] with n hn
  have hh : (pressure m t-pressure m v)/ε n ≤ -1 := by
    rw [div_le_iff₀ (ε_pos n)]
    linarith only [hn]
  rw [sign_formula,max_eq_right hh,min_eq_left (by norm_num),
    show d = -1 from ite_eq_right (not_le.mpr (ht'.1.trans_le ht'.2))]

#print axioms value_limit
#print axioms support

end Entropy

end NonLocalLib.Application.E6Continue
