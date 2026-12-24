module

public import NonLocalLib.Kernel.ImplicitFlow
public import NonLocalLib.Kernel.PowerTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear testing and the accumulated extension energy

The time grid may have nonuniform steps. The bulk coefficient includes
both the quadrature weight in time and the spatial extension density.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.ImplicitFlow
open Real MeasureTheory

variable {a b p m : ℝ}

theorem tangent (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^p - b^p ≤ p * a^(p-1) * (a-b) := by
  rcases le_or_gt b a with h|h
  · exact PowerTest.cutoff hp hb h
  have h0 := zero_le_one.trans hp.le
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => s^p)
    (fun s => p * s^(p-1)) h (continuous_rpow_const h0).continuousOn
    (fun _ _ => hasDerivAt_rpow_const (Or.inr hp.le))
  have he' := (eq_div_iff (sub_pos.mpr h).ne').mp he
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow ha ht.1.le (sub_nonneg.mpr hp.le)) h0) (sub_pos.mpr h).le
  linarith only [hle,he']

theorem magnitude (hm : 0 < m) (x : ℝ) : |pressure m x| = |x|^m := by
  rcases le_total 0 x with h|h
  · rw [pressure,max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_rpow hm.ne',
      sub_zero,abs_of_nonneg (rpow_nonneg h m),abs_of_nonneg h]
  · rw [pressure,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_rpow hm.ne',
      zero_sub,abs_neg,abs_of_nonneg (rpow_nonneg (neg_nonneg.mpr h) m),abs_of_nonpos h]

theorem work (hm : 0 < m) (x : ℝ) : x * pressure m x = |x|^(m+1) := by
  have h : 0 ≤ x * pressure m x := by
    rcases le_total 0 x with hx|hx
    · exact mul_nonneg hx ((pressure_zero m).symm.trans_le ((pressure_strict hm).monotone hx))
    · exact mul_nonneg_of_nonpos_of_nonpos hx
        (((pressure_strict hm).monotone hx).trans_eq (pressure_zero m))
  rw [← abs_of_nonneg h,abs_mul,magnitude hm,PowerTest.split_power
    (show 1 < m+1 by linarith) (abs_nonneg _),add_sub_cancel_right,mul_comm]

def potential (m x : ℝ) := |x|^(m+1)/(m+1)

theorem support (hm : 0 < m) (x y : ℝ) :
    potential m x - potential m y ≤ (x-y) * pressure m x := by
  have hp : 1 < m+1 := by linarith
  have h := tangent hp (abs_nonneg x) (abs_nonneg y)
  rw [add_sub_cancel_right] at h
  have hxy := le_abs_self (y * pressure m x)
  rw [abs_mul,magnitude hm] at hxy
  have h0 : 0 < m+1 := by positivity
  rw [potential,potential,← sub_div,div_le_iff₀ h0]
  have hw := work hm x
  have hw' := PowerTest.split_power hp (abs_nonneg x)
  rw [add_sub_cancel_right] at hw'
  rw [sub_mul,hw]
  have hx : |x|^m * |x| = |x|^(m+1) := hw'.symm
  have hz : |x|^m * (|x|-|y|) ≤ |x|^(m+1) - y * pressure m x := by
    linarith only [hx,hxy]
  linarith only [h,mul_le_mul_of_nonneg_left hz h0.le]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

def storage (μ : Measure X) (m : ℝ) (u : X → ℝ) :=
  ∫ x, potential m (u x) ∂μ

def bulk (ν : Measure Y) (ρ G : Y → ℝ) :=
  ∫ y, ρ y * (G y)^2 ∂ν

structure TestedEnergy (μ : Measure X) (ν : Measure Y) (m : ℝ) (u f : X → ℝ)
    (ρ G : Y → ℝ) : Prop where
  now : Integrable (fun x => potential m (u x)) μ
  before : Integrable (fun x => potential m (f x)) μ
  pairing : Integrable (fun x => (u x - f x) * pressure m (u x)) μ
  finite : Integrable (fun y => ρ y * (G y)^2) ν
  weight : 0 ≤ᵐ[ν] ρ
  weak : bulk ν ρ G + (∫ x, (u x - f x) * pressure m (u x) ∂μ) ≤ 0

theorem budget {u f : X → ℝ} {ρ G : Y → ℝ} (hm : 0 < m)
    (t : TestedEnergy μ ν m u f ρ G) :
    0 ≤ bulk ν ρ G ∧ bulk ν ρ G + storage μ m u ≤ storage μ m f := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [t.weight] with y hy
    exact mul_nonneg hy (sq_nonneg _)
  have he : (∫ x, potential m (u x) - potential m (f x) ∂μ) ≤
      ∫ x, (u x - f x) * pressure m (u x) ∂μ :=
    integral_mono (t.now.sub t.before) t.pairing fun x => support hm _ _
  rw [integral_sub t.now t.before] at he
  unfold storage
  linarith only [he,t.weak]

theorem accumulated {P : ℕ → X → ℝ} {ρ G : ℕ → Y → ℝ} {N : ℕ} (hm : 0 < m)
    (steps : ∀ k, k < N → TestedEnergy μ ν m (P (k+1)) (P k) (ρ k) (G k)) :
    (∑ k ∈ Finset.range N, bulk ν (ρ k) (G k)) + storage μ m (P N) ≤ storage μ m (P 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_assoc]
    exact (add_le_add_right (budget hm (steps n (Nat.lt_succ_self n))).2 _).trans
      (ih fun k hk => steps k (Nat.lt_succ_of_lt hk))

end NonLocalLib.Kernel.ImplicitFlow
