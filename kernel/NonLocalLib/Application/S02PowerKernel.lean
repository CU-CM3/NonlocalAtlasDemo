module

public import NonLocalLib.Application.S02Steady
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S02, §4.4 · the integrable power kernel

The value of a singular density at the origin has no effect on these
Lebesgue integrals. Only the interval (0,δ) is needed for integration.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S02.Interface
open MeasureTheory Set Real Filter Topology NonLocalLib.Kernel.Smoothing

def density (α δ s : ℝ) : ℝ :=
  if |s| ≤ δ then ((3 - α) / δ ^ (3 - α)) * |s| ^ (-α) else 0

def op (k u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s : ℝ, k s * (u (x + s) - u x)

def steady (k u : ℝ → ℝ) (ε x : ℝ) : Prop :=
  ε ^ 2 * op k u x + u x - u x ^ 3 = 0

theorem away (c : ℝ) : ∀ᵐ s : ℝ ∂volume, s ≠ c := by
  rw [ae_iff]
  simp

variable {α δ B ε : ℝ} {u k : ℝ → ℝ}

theorem density_integrable (ha : α < 1) (hd : 0 < δ) : Integrable (density α δ) := by
  let f : ℝ → ℝ := (Ioo 0 δ).indicator (fun y : ℝ => y ^ (-α))
  have h : Integrable f := (integrable_indicator_iff measurableSet_Ioo).mpr
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hd).mpr (by linarith))
  refine ((h.add (h.comp_sub_left 0)).const_mul ((3 - α) / δ ^ (3 - α))).congr ?_
  filter_upwards [away 0, away δ, away (-δ)] with s h0 h1 h2
  simp only [Pi.add_apply, zero_sub, f, indicator, mem_Ioo, density]
  rcases lt_or_gt_of_ne h0 with hs | hs
  · rw [abs_of_neg hs]
    simp only [not_lt.mpr hs.le, false_and, ite_false, zero_add, neg_pos.mpr hs, true_and]
    rcases lt_or_gt_of_ne (show -s ≠ δ by intro h'; apply h2; linarith) with lt | lt
    · simp [lt, lt.le]
    · simp [not_le.mpr lt, not_lt.mpr lt.le]
  · rw [abs_of_pos hs]
    simp only [hs, true_and, not_lt.mpr (neg_nonpos.mpr hs.le), false_and, ite_false, add_zero]
    rcases lt_or_gt_of_ne h1 with lt | lt
    · simp [lt, lt.le]
    · simp [not_le.mpr lt, not_lt.mpr lt.le]

theorem density_continuous (α δ : ℝ) :
    ∀ᵐ s : ℝ ∂volume, ContinuousAt (density α δ) s := by
  filter_upwards [away 0, away δ, away (-δ)] with s h0 h1 h2
  have hc : ContinuousAt (fun t : ℝ => |t|) s := continuous_abs.continuousAt
  by_cases h : |s| < δ
  · have hp : ContinuousAt (fun t : ℝ => ((3 - α) / δ ^ (3 - α)) * |t| ^ (-α)) s :=
      continuousAt_const.mul ((Real.continuousAt_rpow_const |s| (-α)
        (.inl (abs_ne_zero.mpr h0))).comp hc)
    apply hp.congr
    filter_upwards [hc.eventually (gt_mem_nhds h)] with t ht
    simp [density, le_of_lt (show |t| < δ from ht)]
  · have hlt : δ < |s| := by
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs] at h ⊢
        exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h1)
      · rw [abs_of_nonpos hs] at h ⊢
        exact lt_of_le_of_ne (le_of_not_gt h) (by intro e; apply h2; linarith)
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [hc.eventually (lt_mem_nhds hlt)] with t ht
    simp [density, not_le.mpr (show δ < |t| from ht)]

theorem decreasing (ha : 0 ≤ α) (ha' : α < 1) (hd : 0 < δ) {s t : ℝ}
    (hs : s ≠ 0) (hst : |s| ≤ |t|) : density α δ t ≤ density α δ s := by
  have hc : 0 ≤ (3 - α) / δ ^ (3 - α) :=
    div_nonneg (by linarith) (Real.rpow_nonneg hd.le _)
  unfold density
  split_ifs with ht hx hy
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hs) hst (neg_nonpos.mpr ha)) hc
  · exact (hx (hst.trans ht)).elim
  · exact mul_nonneg hc (Real.rpow_nonneg (abs_nonneg _) _)
  · exact le_rfl

theorem physical (hk : Integrable k) (hu : AEStronglyMeasurable u volume)
    (hb : ∀ᵐ y ∂volume, ‖u y‖ ≤ B)
    (x : ℝ) (h : steady k u ε x) :
    u x ^ 3 + (ε ^ 2 * (∫ s, k s) - 1) * u x = ε ^ 2 * average k u x := by
  have hi : Integrable (fun s => k s * u (x + s)) :=
    hk.mul_bdd (g := fun s => u (x + s)) (c := B)
      (hu.comp_measurePreserving (measurePreserving_add_left volume x))
      ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae hb)
  unfold steady op at h
  simp_rw [mul_sub] at h
  rw [integral_sub hi (hk.mul_const (u x)), integral_mul_const] at h
  unfold NonLocalLib.Kernel.Smoothing.average
  linarith only [h]

end NonLocalLib.Application.S02.Interface
