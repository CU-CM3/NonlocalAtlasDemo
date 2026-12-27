module

public import NonLocalLib.Application.F5ScaleOuterRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the signed outer contribution on all larger balls
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


theorem far_vanish [NeZero n] (hs : 0 < s) (hr : 0 < r) (he : MeasurableSet E) (q : X) :
    Tendsto (fun j : ℕ => truncated s (2^j * r) E q) atTop (𝓝 0) := by
  have hg : Integrable (fun y : X => cut s r (y-q)) vol := (int_cut hs hr).comp_sub_right q
  have hb : Tendsto (fun j : ℕ => (2:ℝ)^j * r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hr
  unfold truncated
  rw [← integral_zero X ℝ]
  apply tendsto_integral_of_dominated_convergence (fun y => cut s r (y-q))
    (fun j => (int_signed hs (by positivity) he q).aestronglyMeasurable) hg
  · intro j
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,phase_abs,one_mul,abs_of_nonneg (cut_nonneg _ _ _)]
    exact cut_mono s (le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))) _
  filter_upwards with y
  apply tendsto_const_nhds.congr'
  filter_upwards [hb.eventually (eventually_gt_atTop ‖y-q‖)] with i hi
  change ‖y-q‖ < 2^i * r at hi
  simp [cut,hi.not_ge]

def Annuli (E : Set X) (q : X) (r a α : ℝ) :=
  ∀ u ≥ r, ∃ e : X, ‖e‖=1 ∧ Paired E q e (2*u) (a*u^(1+α))

def tailC (n : ℕ) (s α : ℝ) := ringConstant n / (1 - (2:ℝ)^(α-s))

theorem tailC_nonneg (n : ℕ) (ha : α < s) : 0 ≤ tailC n s α := by
  have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (sub_neg.mpr ha)
  exact div_nonneg (mul_nonneg (by positivity) (div_nonneg (pack_nonneg n) (by norm_num))) (sub_nonneg.mpr h.le)

theorem tail_lower [NeZero n] (hs : 0 < s) (ha : α < s) (hr : 0 < r) (hb : 0 < a)
    (he : MeasurableSet E) (h : Annuli E q r a α) :
    0 ≤ truncated s r E q + tailC n s α * a * r^(α-s) := by
  have hc := tailC_nonneg n ha
  have hstep (R : ℝ) (hR : r ≤ R) :
      truncated s (2*R) E q + tailC n s α * a * (2*R)^(α-s) ≤
        truncated s R E q + tailC n s α * a * R^(α-s) := by
    obtain ⟨e,hu,hp⟩ := h R hR
    have hr' := hr.trans_le hR
    have h₁ := ring_lower hs hr' he (by positivity) hu hp
    rw [ring_cost hr'] at h₁
    have hd := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (sub_neg.mpr ha)
    have hf : ringConstant n = tailC n s α * (1 - (2:ℝ)^(α-s)) :=
      (div_mul_cancel₀ _ (sub_pos.mpr hd).ne').symm
    rw [hf] at h₁
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr'.le]
    linarith only [h₁]
  have hall (j : ℕ) :
      truncated s (2^j*r) E q + tailC n s α * a * (2^j*r)^(α-s) ≤
        truncated s r E q + tailC n s α * a * r^(α-s) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (hstep _ (le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num)))).trans ih
  exact le_of_tendsto (far_vanish hs hr he q) (Eventually.of_forall fun j =>
    (le_add_of_nonneg_right (by positivity)).trans (hall j))

#print axioms tail_lower

end NonLocalLib.Application.F5.FlatScale
