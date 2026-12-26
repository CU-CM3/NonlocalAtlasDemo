module

public import NonLocalLib.Application.F5ContinueTruncation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform error bound for a spherical comparison

Pair the directions z and -z. Only a parabolic strip can contribute a
negative imbalance. Its volume on the ball of radius δ is O(δ^(n+1)).
Summing the resulting shell estimates requires exactly s < 1.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Curvature
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5.Blowup
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s r t δ : ℝ} {e x p : Space n}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def bent (e : X) := {z : X | |⟪e,z⟫| ≤ ‖z‖^2}

theorem bent_meas (e : X) : MeasurableSet (bent e) :=
  (isClosed_le (show Continuous (fun z : X => |⟪e,z⟫|) by fun_prop)
    (show Continuous (fun z : X => ‖z‖^2) by fun_prop)).measurableSet

def packConstant (n : ℕ) := 8 * (volume : Measure (Space n)).real (ball 0 2)

theorem pack_nonneg (n : ℕ) : 0 ≤ packConstant n :=
  mul_nonneg (by norm_num) ENNReal.toReal_nonneg

theorem strip_volume (he : ‖e‖ = 1) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    (vol).real (strip e δ) ≤ packConstant n * δ := by
  let M := ⌊1/(4*δ)⌋₊
  have h₁ : (M:ℝ) ≤ 1/(4*δ) := Nat.floor_le (by positivity)
  have h₂ : 1/(4*δ) < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : 2 ≤ 1/(4*δ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h₄ : 0 < (M:ℝ) := by linarith
  have h₅ : δ < 1/(2*(M:ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  have h₆ : 1 ≤ (M:ℝ)*(8*δ) := by
    have h : 1/(4*δ) ≤ 2*(M:ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hv := strip_pack h₄ he h₅
  have hn : 0 ≤ (vol).real (strip e δ) := ENNReal.toReal_nonneg
  refine (le_mul_of_one_le_left hn h₆).trans ?_
  unfold packConstant
  linarith only [mul_le_mul_of_nonneg_right hv hd.le]

theorem bent_volume (he : ‖e‖ = 1) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    (vol).real (bent e ∩ ball 0 δ) ≤ δ^n * (packConstant n * δ) := by
  have hsub : bent e ∩ ball 0 δ ⊆ δ • strip e δ := by
    rintro z ⟨hz,hr⟩
    rw [mem_smul_set_iff_inv_smul_mem₀ hd.ne']
    rw [mem_ball_zero_iff] at hr
    constructor
    · rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hd]
      simpa using hr
    change |⟪e,δ⁻¹ • z⟫| ≤ δ
    rw [real_inner_smul_right,abs_mul,abs_of_pos (by positivity),inv_mul_le_iff₀ hd]
    exact le_trans hz (by nlinarith [norm_nonneg z] : ‖z‖^2 ≤ δ*δ)
  have hvol : vol (δ • strip e δ) = ENNReal.ofReal (δ^n) * vol (strip e δ) := by
    rw [(vol).addHaar_smul]; simp [Space,abs_of_pos hd]
  have hf : vol (δ • strip e δ) ≠ ∞ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
      measure_ball_lt_top.ne (measure_mono inter_subset_left))
  refine (measureReal_mono hsub hf).trans ?_
  rw [measureReal_def,hvol,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_mul_of_nonneg_left (strip_volume he hd hd') (by positivity)

def shell (s r t : ℝ) (z : X) := cut s r z - cut s t z
def loss (s r t : ℝ) (e : X) := (bent e).indicator (shell s r t)
def cost (n : ℕ) (s : ℝ) := packConstant n * (1/2:ℝ)^power n s

def error (n : ℕ) (s : ℝ) := cost n s / (1 - (1/2:ℝ)^(1-s))

theorem frac_lt (hs' : s < 1) : (1/2:ℝ)^(1-s) < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hs')

theorem error_nonneg (n : ℕ) (hs' : s < 1) : 0 ≤ error n s :=
  div_nonneg (mul_nonneg (pack_nonneg _) (by positivity)) (sub_nonneg.mpr (frac_lt hs').le)

theorem cost_eq (hd : 0 < δ) (n : ℕ) (s : ℝ) :
    (δ^n * (packConstant n * δ)) * (δ/2)^power n s = cost n s * δ^(1-s) := by
  rw [show δ/2 = δ*(1/2) by ring,Real.mul_rpow hd.le (by norm_num)]
  have h : δ^n * δ * δ^power n s = δ^(1-s) := by
    conv_lhs =>
      arg 1; arg 2; rw [← Real.rpow_one δ]
    rw [← Real.rpow_natCast,← Real.rpow_add hd,← Real.rpow_add hd]
    unfold power
    ring_nf
  unfold cost
  rw [← h]
  ring

variable [NeZero n]

theorem int_shell (hs : 0 < s) (hr : 0 < r) (ht : 0 < t) :
    Integrable (shell (n:=n) s r t) vol :=
  (int_cut hs hr).sub (int_cut hs ht)

theorem int_loss (hs : 0 < s) (hr : 0 < r) (ht : 0 < t) (e : X) :
    Integrable (loss s r t e) vol := (int_shell hs hr ht).indicator (bent_meas e)

theorem one_shell (hs : 0 < s) (he : ‖e‖ = 1) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    (∫ z, loss s (δ/2) δ e z) ≤ cost n s * δ^(1-s) := by
  let D := bent e ∩ ball 0 δ
  have hf : vol D ≠ ∞ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  have hm : MeasurableSet D := (bent_meas e).inter measurableSet_ball
  have hi : Integrable (D.indicator (fun _ => (δ/2) ^ power n s)) vol :=
    (integrableOn_const hf).integrable_indicator hm
  have h : ∀ z, loss s (δ/2) δ e z ≤ D.indicator (fun _ => (δ/2)^power n s) z := by
    intro z
    by_cases hE : z ∈ bent e
    · by_cases h : ‖z‖ < δ
      · rw [indicator_of_mem (show z ∈ D from ⟨hE,mem_ball_zero_iff.mpr h⟩),loss,
          indicator_of_mem hE,shell]
        exact (sub_le_self _ (cut_nonneg _ _ _)).trans (cut_le hs (half_pos hd) z)
      have h₁ : δ ≤ ‖z‖ := le_of_not_gt h
      have h₂ : δ/2 ≤ ‖z‖ := by linarith
      simp [loss,shell,cut,h₁,h₂,D,indicator,hE,h]
    simp [loss,D,indicator,hE]
  refine (integral_mono (int_loss hs (half_pos hd) hd e) hi h).trans ?_
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,← cost_eq hd]
  exact mul_le_mul_of_nonneg_right (bent_volume he hd hd') (by positivity)

theorem sum_loss (hs : 0 < s) (hs' : s < 1) (he : ‖e‖ = 1)
    (hr : 0 < r) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    (∫ z, loss s r δ e z) ≤ error n s * δ^(1-s) := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul δ
  rw [mul_zero] at hlim
  obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds hr)).exists
  change δ * (1/2)^m < r at hm
  clear hlim
  induction m generalizing δ with
  | zero =>
    have hh : δ ≤ r := by simpa using hm.le
    refine (integral_nonpos (f:=loss s r δ e) fun z => ?_).trans
      (mul_nonneg (error_nonneg _ hs') (by positivity))
    by_cases h : z ∈ bent e
    · rw [loss,indicator_of_mem h,shell]
      exact sub_nonpos.mpr (cut_mono s hh z)
    simp [loss,h]
  | succ m ih =>
    have hsm : δ/2 * (1/2)^m < r := by
      rw [pow_succ] at hm
      linarith only [hm]
    have h₁ := ih (half_pos hd) (by linarith) hsm
    have h₂ := one_shell hs he hd hd'
    have heq : loss s r δ e = (fun z => loss s r (δ/2) e z + loss s (δ/2) δ e z) := by
      funext z
      by_cases h : z ∈ bent e
      · simp only [loss,indicator_of_mem h,shell]; ring
      simp [loss,h]
    rw [heq,integral_add (int_loss hs hr (half_pos hd) e) (int_loss hs (half_pos hd) hd e)]
    refine (add_le_add h₁ h₂).trans_eq ?_
    have hc : cost n s = error n s * (1 - (1/2:ℝ)^(1-s)) :=
      (div_mul_cancel₀ _ (sub_pos.mpr (frac_lt hs')).ne').symm
    rw [hc,show δ/2 = δ*(1/2) by ring,Real.mul_rpow hd.le (by norm_num)]
    ring

#print axioms sum_loss

end NonLocalLib.Application.F5.Curvature
