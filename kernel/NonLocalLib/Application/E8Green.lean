module

public import NonLocalLib.Application.E8
public import NonLocalLib.Application.E8Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# E8 · From a Green identity to a delayed comparison

Conditional replacements of Theorems 5.2, 2.6 and 2.5 of the 2015
journal article, PDF pp. 18 and 6–7. A weighted mass estimate at
one early time and the Green identity replace any assumption of a
two-sided pointwise estimate for the solution. The stationary bound
and the other analytic hypotheses must be checked for each operator.
In particular, the unrestricted spectral case is not asserted.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Green
open Real MeasureTheory Filter Set Topology NonLocalLib.Kernel Delay

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {u : ℝ → X → ℝ} {S Φ : X → ℝ} {G : X → X → ℝ}
variable {m M L K c B : ℝ}

/-- Physical time corresponding to the normalized time k. -/
def clock (m M k : ℝ) := k * M ^ (1 - m)

/-- The coefficient in the lower estimate for the m-th power. -/
def lower (m L K c : ℝ) := c * (L ^ (m - 1)⁻¹) ^ m / (4 * K)

/-- Positive weighted mass M refers to the datum. L and K are fixed
early and late constants. Stationary normalization is G[S]=(m-1) S^m.
The time integral is needed on just one interval. -/
structure Data (μ : Measure X) (u : ℝ → X → ℝ) (S Φ : X → ℝ)
    (G : X → X → ℝ) (m M L K c B : ℝ) : Prop where
  exponent : 1 < m
  mass : 0 < M
  datum : (∫ x, Φ x * u 0 x ∂μ) = M
  early : 0 < L
  order : L < K
  green : 0 < c
  profile : 0 < B
  late : 4 * ((m - 1) * B) ≤ c * K ^ (m - 1)⁻¹
  phi : ∀ x, 0 < Φ x
  pos : ∀ t > 0, ∀ x, 0 ≤ u t x
  posS : ∀ x, 0 < S x
  floor : ∀ x y, c * Φ x * Φ y ≤ G x y
  ceiling : ∀ x, S x ^ m ≤ B * Φ x
  scale : ∀ x, MonotoneOn (fun t : ℝ => t ^ (m - 1)⁻¹ * u t x) (Ioi 0)
  limit : ∀ x, Tendsto (fun t : ℝ => t ^ (m - 1)⁻¹ * u t x) atTop (𝓝 (S x))
  weight : Integrable (fun y => Φ y * u (clock m M L) y) μ
  retained : M / 2 ≤ ∫ y, Φ y * u (clock m M L) y ∂μ
  pot : ∀ x t, 0 < t → Integrable (fun y => G x y * u t y) μ
  steady : ∀ x, Integrable (fun y => G x y * S y) μ
  stationary : ∀ x, (∫ y, G x y * S y ∂μ) = (m - 1) * S x ^ m
  time : ∀ x, IntegrableOn (fun s => u s x ^ m) (Icc (clock m M L) (clock m M K))
  identity : ∀ x, (∫ s in Icc (clock m M L) (clock m M K), u s x ^ m) =
    (∫ y, G x y * u (clock m M L) y ∂μ) - (∫ y, G x y * u (clock m M K) y ∂μ)

/-- Only propagation of an initial order against a translated solution is needed. -/
def Comparison (u : ℝ → X → ℝ) (S : X → ℝ) (m : ℝ) : Prop :=
  ∀ τ d : ℝ, 0 < τ → 0 < d → (∀ x, S x / (τ + d) ^ (m - 1)⁻¹ ≤ u τ x) →
    ∀ t : ℝ, τ ≤ t → ∀ x, S x / (t + d) ^ (m - 1)⁻¹ ≤ u t x

theorem clock_pos (h : 0 < M) {k : ℝ} (hk : 0 < k) : 0 < clock m M k :=
  mul_pos hk (rpow_pos_of_pos h _)

theorem clock_power (hm : 1 < m) (h : 0 < M) {k : ℝ} (hk : 0 < k) :
    (clock m M k) ^ (m - 1)⁻¹ = k ^ (m - 1)⁻¹ / M := by
  unfold clock
  rw [mul_rpow hk.le (rpow_nonneg h.le _), ← rpow_mul h.le, show 1 - m = -(m - 1) by ring,
    neg_mul, mul_inv_cancel₀ (sub_pos.mpr hm).ne', rpow_neg h.le, rpow_one, div_eq_mul_inv]

variable (h : Data μ u S Φ G m M L K c B)
include h

theorem upper (x : X) {t : ℝ} (ht : 0 < t) : u t x ≤ S x / t ^ (m - 1)⁻¹ := by
  rw [le_div_iff₀ (rpow_pos_of_pos ht _), mul_comm]
  refine ge_of_tendsto (h.limit x) ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.scale x ht (ht.trans_le hs) hs

theorem early_potential (x : X) :
    c * Φ x * (M / 2) ≤ ∫ y, G x y * u (clock m M L) y ∂μ := by
  have ht : 0 < clock m M L := clock_pos h.mass h.early
  refine le_trans (mul_le_mul_of_nonneg_left h.retained (mul_pos h.green (h.phi x)).le) ?_
  rw [← integral_const_mul]
  refine integral_mono (h.weight.const_mul _) (h.pot x _ ht) ?_
  intro y
  dsimp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.floor x y) (h.pos _ ht y)

theorem late_potential (x : X) :
    (∫ y, G x y * u (clock m M K) y ∂μ) ≤ c * Φ x * (M / 4) := by
  have hk := h.early.trans h.order
  have ht : 0 < clock m M K := clock_pos h.mass hk
  have ht' := rpow_pos_of_pos ht (m - 1)⁻¹
  have hm := sub_pos.mpr h.exponent
  have hp := h.phi x
  have hM := h.mass
  have hr := rpow_pos_of_pos hk (m - 1)⁻¹
  apply (mul_le_mul_iff_right₀ ht').mp
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ y, G x y * S y ∂μ := by
      refine integral_mono ((h.pot x _ ht).const_mul _) (h.steady x) ?_
      intro y
      dsimp
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (le_trans ?_ (h.floor x y))
      · rw [mul_comm]
        exact (le_div_iff₀ ht').mp (upper h y ht)
      · exact (mul_pos (mul_pos h.green hp) (h.phi y)).le
    _ ≤ (m - 1) * (B * Φ x) := by
      rw [h.stationary]
      exact mul_le_mul_of_nonneg_left (h.ceiling x) hm.le
    _ ≤ _ := by
      rw [clock_power h.exponent h.mass hk]
      calc
        _ = 4 * ((m - 1) * B) * (Φ x / 4) := by ring
        _ ≤ c * K ^ (m - 1)⁻¹ * (Φ x / 4) :=
          mul_le_mul_of_nonneg_right h.late (by positivity)
        _ = _ := by field_simp

theorem time_bound (x : X) {t : ℝ} (ht : clock m M K ≤ t) :
    (∫ s in Icc (clock m M L) (clock m M K), u s x ^ m) ≤
    K * M * (t ^ (m - 1)⁻¹ * u t x) ^ m / (L ^ (m - 1)⁻¹) ^ m := by
  have hl := h.early
  have hk := hl.trans h.order
  have hM := h.mass
  have he : 0 < clock m M L := clock_pos hM hl
  have hT : 0 < clock m M K := clock_pos hM hk
  have ht' := hT.trans_le ht
  have hm := zero_lt_one.trans h.exponent
  have ha := (inv_pos.mpr (sub_pos.mpr h.exponent)).le
  let z := t ^ (m - 1)⁻¹ * u t x
  have hz : 0 ≤ z := mul_nonneg (rpow_nonneg ht'.le _) (h.pos _ ht' x)
  have hr := rpow_pos_of_pos he (m - 1)⁻¹
  calc
    _ ≤ ∫ _s in Icc (clock m M L) (clock m M K), (z / (clock m M L) ^ (m - 1)⁻¹) ^ m := by
      refine setIntegral_mono_on (h.time x) (integrableOn_const measure_Icc_lt_top.ne)
        measurableSet_Icc ?_
      intro s hs
      have hs' := he.trans_le hs.1
      apply rpow_le_rpow (h.pos _ hs' x) _ hm.le
      rw [le_div_iff₀ hr, mul_comm]
      exact (mul_le_mul_of_nonneg_right (rpow_le_rpow he.le hs.1 ha) (h.pos _ hs' x)).trans
        (h.scale x hs' ht' (hs.2.trans ht))
    _ ≤ clock m M K * (z / (clock m M L) ^ (m - 1)⁻¹) ^ m := by
      rw [setIntegral_const, volume_real_Icc, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ he.le) hT.le)
        (rpow_nonneg (div_nonneg hz hr.le) _)
    _ = _ := by
      rw [clock_power h.exponent hM hl, div_div_eq_mul_div, div_rpow (mul_nonneg hz hM.le)
        (rpow_nonneg hl.le _), mul_rpow hz hM.le]
      unfold clock
      rw [rpow_sub hM, rpow_one]
      dsimp [z]
      field_simp

theorem lower_pos : 0 < lower m L K c := by
  have hk := h.early.trans h.order
  exact div_pos (mul_pos h.green (rpow_pos_of_pos (rpow_pos_of_pos h.early _) _))
    (mul_pos (by norm_num) hk)

theorem power_floor (x : X) {t : ℝ} (ht : clock m M K ≤ t) :
    lower m L K c * Φ x ≤ (t ^ (m - 1)⁻¹ * u t x) ^ m := by
  have hm := h.mass
  have hl := h.early
  have hk := hl.trans h.order
  have hp := rpow_pos_of_pos (rpow_pos_of_pos hl (m - 1)⁻¹) m
  have h1 := time_bound h x ht
  rw [h.identity] at h1
  have h2 : c * Φ x * (M / 4) ≤
      K * M * (t ^ (m - 1)⁻¹ * u t x) ^ m / (L ^ (m - 1)⁻¹) ^ m := by
    linarith only [h1, early_potential h x, late_potential h x]
  unfold lower
  field_simp at h2 ⊢
  linarith only [h2]

-- claim: E8-t5-2@2
/-- Conditional two-sided Harnack estimate (50)–(51). The lower
bound comes from a drop of Green potential, not from pointwise
positivity at the waiting time. The data include stationary control
and retention of half the weighted mass at one earlier time. -/
theorem harnack :
    0 < (lower m L K c) ^ m⁻¹ ∧ 0 < B ^ m⁻¹ ∧
    ∀ t ≥ clock m M K, ∀ x,
      ((lower m L K c) ^ m⁻¹ * Φ x ^ m⁻¹) / t ^ (m - 1)⁻¹ ≤ u t x ∧
      u t x ≤ (B ^ m⁻¹ * Φ x ^ m⁻¹) / t ^ (m - 1)⁻¹ := by
  have h0 := lower_pos h
  refine ⟨rpow_pos_of_pos h0 _, rpow_pos_of_pos h.profile _, ?_⟩
  intro t ht x
  have ht' := (clock_pos h.mass (h.early.trans h.order)).trans_le ht
  have hm := zero_lt_one.trans h.exponent
  constructor
  · rw [div_le_iff₀ (rpow_pos_of_pos ht' _), mul_comm (u t x),
      ← mul_rpow h0.le (h.phi x).le]
    exact (rpow_inv_le_iff_of_pos (mul_pos h0 (h.phi x)).le
      (mul_nonneg (rpow_nonneg ht'.le _) (h.pos _ ht' x)) hm).mpr (power_floor h x ht)
  · exact E8Dual.upper_from_profile h.exponent u x (h.posS x).le h.profile.le (h.phi x).le
      (h.ceiling x) (h.scale x) (h.limit x) ht'

#print axioms harnack

/-- Delay as a fixed multiple of K M^(1-m). -/
def delay (m M L K c B : ℝ) :=
  (1 + (B ^ m⁻¹ / (lower m L K c) ^ m⁻¹) ^ (m - 1)) * clock m M K

theorem waits : clock m M K ≤ delay m M L K c B := by
  have hh := harnack h
  have hp := div_pos hh.2.1 hh.1
  unfold delay
  exact le_mul_of_one_le_left (clock_pos h.mass (h.early.trans h.order)).le
    (le_add_of_nonneg_right (rpow_nonneg hp.le _))

theorem initial_shift (x : X) :
    S x / (clock m M K + delay m M L K c B) ^ (m - 1)⁻¹ ≤ u (clock m M K) x := by
  let T := clock m M K
  let F := B ^ m⁻¹ / (lower m L K c) ^ m⁻¹
  have ht : 0 < T := clock_pos h.mass (h.early.trans h.order)
  have hh := harnack h
  have hf : 0 < F := div_pos hh.2.1 hh.1
  have hm := zero_lt_one.trans h.exponent
  have ha := sub_pos.mpr h.exponent
  have hs := rpow_le_rpow (rpow_nonneg (h.posS x).le m) (h.ceiling x) (inv_pos.mpr hm).le
  rw [rpow_rpow_inv (h.posS x).le hm.ne', mul_rpow h.profile.le (h.phi x).le] at hs
  have hp := mul_pos (rpow_pos_of_pos hf (m - 1)) ht
  have hv : F ^ (m - 1) * T ≤ T + delay m M L K c B := by
    change F ^ (m - 1) * T ≤ T + (1 + F ^ (m - 1)) * T
    linarith only [ht]
  calc
    _ ≤ S x / (F ^ (m - 1) * T) ^ (m - 1)⁻¹ :=
      div_le_div_of_nonneg_left (h.posS x).le (rpow_pos_of_pos hp _)
        (rpow_le_rpow hp.le hv (inv_pos.mpr ha).le)
    _ ≤ (B ^ m⁻¹ * Φ x ^ m⁻¹) / (F ^ (m - 1) * T) ^ (m - 1)⁻¹ :=
      div_le_div_of_nonneg_right hs (rpow_nonneg hp.le _)
    _ = ((lower m L K c) ^ m⁻¹ * Φ x ^ m⁻¹) / T ^ (m - 1)⁻¹ := by
      rw [mul_rpow (rpow_nonneg hf.le _) ht.le, rpow_rpow_inv hf.le ha.ne']
      have hb := h.profile
      have hc := lower_pos h
      dsimp [F]
      field_simp
    _ ≤ _ := (hh.2.2 T le_rfl x).1

theorem delayed (cmp : Comparison u S m) {t : ℝ} (ht : clock m M K ≤ t) :
    bracket (m - 1)⁻¹ (delay m M L K c B) S u t := by
  have he : 0 < clock m M K := clock_pos h.mass (h.early.trans h.order)
  exact fun x => ⟨cmp _ _ he (he.trans_le (waits h)) (initial_shift h) _ ht x,
    upper h x (he.trans_le ht)⟩

-- claim: E8-t2-6@2
/-- Relative error (21) at and after the explicit delay. Comparison
propagates an order derived at K M^(1-m) from the potential identity.
This does not identify the shifted logarithmic and physical errors. -/
theorem relative_rate (cmp : Comparison u S m) :
    0 < delay m M L K c B ∧ ∀ t ≥ delay m M L K c B, ∀ x,
      |u t x / (S x / t ^ (m - 1)⁻¹) - 1| ≤
        (2 / (m - 1)) * (delay m M L K c B / (t + delay m M L K c B)) := by
  have hd := (clock_pos h.mass (h.early.trans h.order)).trans_le (waits h)
  refine ⟨hd, ?_⟩
  intro t ht
  exact E8.relativeError h.exponent hd ht h.posS (delayed h cmp ((waits h).trans ht))

#print axioms relative_rate

-- claim: E8-t2-5@2
/-- Both (19) and (20), with explicit uniform constants: physical
time t and logarithmic time log(1+t) use their own scalings. -/
theorem both_rates (cmp : Comparison u S m) {R : ℝ} (bound : ∀ x, S x ≤ R)
    (hi : Integrable S μ) (hj : ∀ t > 0, Integrable (u t) μ) :
    ∀ t ≥ max 1 (clock m M K),
      (∀ x, t ^ (m - 1)⁻¹ * |u t x - S x / t ^ (m - 1)⁻¹| ≤
        ((m - 1)⁻¹ * delay m M L K c B * R) / t) ∧
      (∫ x, |(1 + t) ^ (m - 1)⁻¹ * u t x - S x| ∂μ) ≤
        (coefficient (m - 1)⁻¹ (delay m M L K c B) * (∫ x, S x ∂μ)) * exp (-log (1 + t)) := by
  intro t ht
  obtain ⟨ht1,htK⟩ := max_le_iff.mp ht
  have ht0 := zero_lt_one.trans_le ht1
  have hd := (relative_rate h cmp).1
  have h0 := rpow_pos_of_pos ht0 (m - 1)⁻¹
  have r := E8.rates h.exponent ht1 hd.le (fun x => (h.posS x).le) hi
    (hj t ht0) (delayed h cmp htK)
  refine ⟨?_, r.2.1⟩
  intro x
  rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, mul_sub, mul_div_cancel₀ _ h0.ne']
  refine (r.1 x).trans ?_
  calc
    _ ≤ (m - 1)⁻¹ * (delay m M L K c B / t) * R :=
      mul_le_mul_of_nonneg_left (bound x)
        (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h.exponent.le)) (div_pos hd ht0).le)
    _ = _ := by ring

#print axioms both_rates

end NonLocalLib.Application.E8Green
