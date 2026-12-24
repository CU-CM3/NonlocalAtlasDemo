module

public import NonLocalLib.Kernel.Symbol
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One-dimensional normalized Fourier symbols

The profile need not be integrable at zero. We only assume a finite second
moment, which also gives measurability of the regularized integrand. No
step splits a potentially divergent integral into two separate integrals.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace NonLocalLib.Kernel.Symbol

/-- Unit second moment on the positive half of a symmetric support.
The profile is used only on (0,1], so there is no value constraint at zero. -/
structure Normalized (ρ : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x
  finite : IntegrableOn (fun x => ρ x * x ^ 2) (Ioc (0 : ℝ) 1)
  mass : (∫ x in Ioc (0 : ℝ) 1, ρ x * x ^ 2) = 1

def mode (ρ : ℝ → ℝ) (b x : ℝ) : ℝ := ρ x * gap (b * x)

/-- Positive half of the unscaled symbol. -/
def half (ρ : ℝ → ℝ) (b : ℝ) : ℝ := ∫ x in Ioc (0 : ℝ) 1, mode ρ b x

/-- Eigenvalue of the negative diffusion operator. -/
def eigen (ρ : ℝ → ℝ) (δ n : ℝ) : ℝ := 2 * half ρ (δ * |n|) / δ ^ 2

namespace Normalized

variable {ρ : ℝ → ℝ} (H : Normalized ρ)
include H

theorem mode_nonneg (b : ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 ≤ mode ρ b x :=
  mul_nonneg (H.nonneg x hx) (Symbol.nonneg _)

theorem mode_le (b : ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    mode ρ b x ≤ b ^ 2 / 2 * (ρ x * x ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (upper (b * x)) (H.nonneg x hx)).trans_eq ?_
  ring

theorem integrable (b : ℝ) : IntegrableOn (mode ρ b) (Ioc (0 : ℝ) 1) := by
  have hM : Integrable (fun x => ρ x * x ^ 2)
      (volume.restrict (Ioc (0 : ℝ) 1)) := H.finite
  apply (hM.const_mul (b ^ 2 / 2)).mono_nonneg
  · have h : Measurable (fun x : ℝ => gap (b * x) / x ^ 2) := by
      unfold gap
      fun_prop
    refine (hM.aestronglyMeasurable.mul h.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    simp only [Pi.mul_apply, mode]
    field_simp
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact H.mode_nonneg b hx
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact H.mode_le b hx

theorem compare {b c : ℝ}
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, c * x ^ 2 ≤ gap (b * x)) :
    c ≤ half ρ b := by
  have hM : Integrable (fun x => ρ x * x ^ 2)
      (volume.restrict (Ioc (0 : ℝ) 1)) := H.finite
  have hcmp := setIntegral_mono_on (hM.const_mul c) (H.integrable b)
    measurableSet_Ioc (fun x hx => by
      unfold mode
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (h x hx) (H.nonneg x hx)))
  rw [integral_const_mul, H.mass, mul_one] at hcmp
  exact hcmp

/-- Bounds the difference from the local quadratic symbol uniformly in frequency. -/
theorem defect_bound (b : ℝ) :
    0 ≤ b ^ 2 - 2 * half ρ b ∧ b ^ 2 - 2 * half ρ b ≤ b ^ 4 / 12 := by
  have hM : Integrable (fun x => ρ x * x ^ 2)
      (volume.restrict (Ioc (0 : ℝ) 1)) := H.finite
  have h := setIntegral_mono_on (H.integrable b) (hM.const_mul (b ^ 2 / 2))
    measurableSet_Ioc (fun _ hx => H.mode_le b hx)
  rw [integral_const_mul, H.mass, mul_one] at h
  have hu : half ρ b ≤ b ^ 2 / 2 := h
  have hl : b ^ 2 / 2 - b ^ 4 / 24 ≤ half ρ b := by
    apply H.compare
    intro x hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx.1, hx.2]
    have hx4 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)
    nlinarith only [(defect (b * x)).2, mul_le_mul_of_nonneg_left hx4
      (show 0 ≤ b ^ 4 by positivity)]
  constructor <;> linarith only [hu, hl]

/-- A nonoscillatory lower bound at low frequencies. -/
theorem principal {b : ℝ} (hb : 0 ≤ b) (hbπ : b ≤ π) :
    2 / π ^ 2 * b ^ 2 ≤ half ρ b := by
  apply H.compare
  intro x hx
  have h : |b * x| ≤ π := by
    rw [abs_of_nonneg (mul_nonneg hb hx.1.le)]
    exact (mul_le_of_le_one_right hb hx.2).trans hbπ
  exact le_trans (le_of_eq (by ring)) (lower h)


omit H in
private theorem split_at {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc (0 : ℝ) 1))
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    (∫ x in Ioc (0 : ℝ) d, f x) + (∫ x in Ioc d 1, f x) =
    ∫ x in Ioc (0 : ℝ) 1, f x := by
  rw [← intervalIntegral.integral_of_le hd.le, ← intervalIntegral.integral_of_le hd1,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).2
      (hf.mono_set (Ioc_subset_Ioc_right hd1)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd1).2
      (hf.mono_set (Ioc_subset_Ioc_left hd.le)))

/-- Translating one copy of the oscillatory integrand by half a period costs
at most the original integral. The shifted domain avoids the singularity. -/
theorem translated {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (b : ℝ) :
    IntegrableOn (fun x => mode ρ b (x - d)) (Ioc d 1) ∧
    (∫ x in Ioc d 1, mode ρ b (x - d)) ≤ half ρ b := by
  have h0 : 0 ≤ 1 - d := sub_nonneg.mpr hd1
  have hs : Ioc (0 : ℝ) (1 - d) ⊆ Ioc (0 : ℝ) 1 :=
    Ioc_subset_Ioc_right (sub_le_self _ hd.le)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).2
    ((H.integrable b).mono_set hs)
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hd1).1
    simpa only [zero_add, sub_add_cancel] using hi.comp_sub_right d
  · rw [← intervalIntegral.integral_of_le hd1, intervalIntegral.integral_comp_sub_right,
      sub_self, intervalIntegral.integral_of_le h0]
    apply setIntegral_mono_set (H.integrable b) _ (Filter.Eventually.of_forall fun _ => @hs _)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact H.mode_nonneg b hx

/-- No oscillatory limit theorem or integrability of the bare density is
needed. On the first half period use the quadratic lower bound. On the tail
pair x with x − π/b, so the two cosines cancel and monotonicity supplies
the weight comparison. -/
theorem high (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1)) {b : ℝ} (hb : π ≤ b) :
    1 ≤ half ρ b := by
  let d := π / b
  have hb0 := pi_pos.trans_le hb
  have hd : 0 < d := div_pos pi_pos hb0
  have hd1 : d ≤ 1 := (div_le_one hb0).mpr hb
  have hbd : b * d = π := mul_div_cancel₀ _ hb0.ne'
  let M := fun x => ρ x * x ^ 2
  have hM : IntegrableOn M (Ioc (0 : ℝ) 1) := H.finite
  have m0 : Integrable M (volume.restrict (Ioc (0 : ℝ) d)) :=
    hM.mono_set (Ioc_subset_Ioc_right hd1)
  have m1 : Integrable M (volume.restrict (Ioc d 1)) :=
    hM.mono_set (Ioc_subset_Ioc_left hd.le)
  have f0 := (H.integrable b).mono_set (Ioc_subset_Ioc_right hd1)
  have f1 := (H.integrable b).mono_set (Ioc_subset_Ioc_left hd.le)
  obtain ⟨shift, bound⟩ := H.translated hd hd1 b
  have left : (∫ x in Ioc (0 : ℝ) d, 2 * M x) ≤ ∫ x in Ioc (0 : ℝ) d, mode ρ b x := by
    apply setIntegral_mono_on (m0.const_mul 2) f0 measurableSet_Ioc
    intro x hx
    have hπ : |b * x| ≤ π := by
      rw [abs_of_pos (mul_pos hb0 hx.1)]
      exact (mul_le_mul_of_nonneg_left hx.2 hb0.le).trans_eq hbd
    have h2 : 2 ≤ 2 / π ^ 2 * b ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < π ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le hb 2) (by norm_num)
    have hlo : 2 * x ^ 2 ≤ gap (b * x) := by
      refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg x)).trans ?_
      exact le_trans (le_of_eq (by ring)) (lower hπ)
    change 2 * (ρ x * x ^ 2) ≤ ρ x * gap (b * x)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hlo (H.nonneg x ⟨hx.1, hx.2.trans hd1⟩)
  have right : (∫ x in Ioc d 1, 2 * M x) ≤
      ∫ x in Ioc d 1, mode ρ b x + mode ρ b (x - d) := by
    apply setIntegral_mono_on (m1.const_mul 2) (f1.add shift) measurableSet_Ioc
    intro x hx
    have hx0 := hd.trans hx.1
    have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨hx0, hx.2⟩
    have hs : x - d ∈ Ioc (0 : ℝ) 1 :=
      ⟨sub_pos.mpr hx.1, (sub_le_self _ hd.le).trans hx.2⟩
    have hcos := half_period (b * x)
    have ht : ρ x ≤ ρ (x - d) := hρ hs hx' (sub_le_self _ hd.le)
    change 2 * (ρ x * x ^ 2) ≤ ρ x * gap (b * x) + ρ (x - d) * gap (b * (x - d))
    rw [mul_sub, hbd]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx.2]
    calc
      _ ≤ 2 * ρ x := by
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (H.nonneg x hx') hx2)
          (by norm_num)
      _ = ρ x * gap (b * x) + ρ x * gap (b * x - π) := by
        rw [← mul_add, hcos, mul_comm]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right ht (Symbol.nonneg _)) _
  rw [integral_const_mul] at left
  rw [integral_const_mul, integral_add f1 shift] at right
  have hm := split_at hM hd hd1
  have hmass : (∫ x in Ioc (0 : ℝ) 1, M x) = 1 := H.mass
  have hf := split_at (H.integrable b) hd hd1
  unfold half at bound ⊢
  linarith only [left, right, bound, hm, hmass, hf]


theorem positive (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1)) {b : ℝ} (hb : 0 < b) :
    0 < half ρ b := by
  rcases le_total b π with h | h
  · exact lt_of_lt_of_le (by positivity) (H.principal hb.le h)
  · exact zero_lt_one.trans_le (H.high hρ h)

/-- The inverse-symbol defect has a uniform bound, even at arbitrarily large
cutoffs. A single constant works for every decreasing normalized profile. -/
theorem inverse_unit (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1)) {b : ℝ} (hb : 0 < b) :
    0 ≤ 1 / (2 * half ρ b) - 1 / b ^ 2 ∧
    1 / (2 * half ρ b) - 1 / b ^ 2 ≤ 1 / 2 := by
  have hpos := H.positive hρ hb
  have ha : 0 < 2 * half ρ b := by positivity
  have hbs : 0 < b ^ 2 := sq_pos_of_pos hb
  rw [div_sub_div 1 1 ha.ne' hbs.ne', one_mul, mul_one]
  obtain ⟨hn, hu⟩ := H.defect_bound b
  refine ⟨div_nonneg hn (by positivity), (div_le_iff₀ (by positivity)).2 ?_⟩
  rcases le_total b π with h | h
  · have hp : π ^ 2 ≤ 16 := by nlinarith only [pi_lt_four, pi_pos]
    have hk : (1 / 8 : ℝ) ≤ 2 / π ^ 2 := by
      rw [le_div_iff₀ (by positivity : 0 < π ^ 2)]
      linarith only [hp]
    have hl := (mul_le_mul_of_nonneg_right hk hbs.le).trans (H.principal hb.le h)
    nlinarith only [hu, mul_le_mul_of_nonneg_right hl hbs.le, sq_nonneg (b ^ 2)]
  · nlinarith only [hpos, mul_le_mul_of_nonneg_right (H.high hρ h) hbs.le]

theorem eigen_pos (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1)) {δ n : ℝ}
    (hδ : 0 < δ) (hn : n ≠ 0) : 0 < eigen ρ δ n :=
  div_pos (mul_pos (by norm_num) (H.positive hρ (mul_pos hδ (abs_pos.mpr hn))))
    (sq_pos_of_pos hδ)

/-- Inverse of the positive nonlocal operator compared with the local inverse. -/
theorem inverse_gap (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1)) {δ n : ℝ}
    (hδ : 0 < δ) (hn : n ≠ 0) :
    |1 / eigen ρ δ n - 1 / n ^ 2| ≤ δ ^ 2 / 2 := by
  have hb := mul_pos hδ (abs_pos.mpr hn)
  have hpos := H.positive hρ hb
  have he : 1 / eigen ρ δ n - 1 / n ^ 2 =
      δ ^ 2 * (1 / (2 * half ρ (δ * |n|)) - 1 / (δ * |n|) ^ 2) := by
    rw [eigen, mul_pow, sq_abs]
    field_simp
  obtain ⟨h0, h1⟩ := H.inverse_unit hρ hb
  rw [he, abs_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by ring)

/-- The local operator regularizes the difference with two inverse factors.
This estimate does not require monotonicity. -/
theorem smoothed_gap {δ n : ℝ} (hδ : 0 < δ) (hn : n ≠ 0) :
    |(n ^ 2 - eigen ρ δ n) / n ^ 4| ≤ δ ^ 2 / 12 := by
  have hd : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hn4 : 0 < n ^ 4 := by positivity
  have h := H.defect_bound (δ * |n|)
  rw [mul_pow, sq_abs, mul_pow, show |n| ^ 4 = n ^ 4 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at h
  rw [eigen]
  have eq : (n ^ 2 - 2 * half ρ (δ * |n|) / δ ^ 2) / n ^ 4 =
      (δ ^ 2 * n ^ 2 - 2 * half ρ (δ * |n|)) / (δ ^ 2 * n ^ 4) := by
    field_simp
  rw [eq, abs_of_nonneg (div_nonneg h.1 (by positivity)),
    div_le_iff₀ (mul_pos hd hn4)]
  exact h.2.trans_eq (by ring)

end Normalized
end NonLocalLib.Kernel.Symbol
