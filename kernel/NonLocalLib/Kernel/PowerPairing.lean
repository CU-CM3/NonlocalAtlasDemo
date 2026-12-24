module

public import NonLocalLib.Kernel.Cutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Vanishing tests at the critical power

An integrable nonnegative density raised to power m is tested against a
nonnegative family bounded in L^(1/(1−m)) and vanishing pointwise. A scaled
Young estimate and dominated convergence suffice, including at the exponent
where a scaling bound by itself does not decay.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Cutoff
open MeasureTheory Filter Set Topology Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℝ}

theorem splitPower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m) (hm1 : m < 1) :
    x ^ m * y ^ (1-m) ≤ x + y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hz|hz
  · have hx0 : x = 0 := by linarith
    rw [hx0, Real.zero_rpow hm.ne', zero_mul]
    linarith
  calc
    _ ≤ (x+y) ^ m * (x+y) ^ (1-m) :=
      mul_le_mul (rpow_le_rpow hx (le_add_of_nonneg_right hy) hm.le)
        (rpow_le_rpow hy (le_add_of_nonneg_left hx) (sub_nonneg.mpr hm1.le))
        (rpow_nonneg hy _) (rpow_nonneg hz.le _)
    _ = x+y := by rw [← rpow_add hz, show m + (1-m) = 1 by ring, rpow_one]

theorem scaledYoung {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < e)
    (hm : 0 < m) (hm1 : m < 1) :
    x ^ m * y ≤ (e ^ m / e) * x + e ^ m * y ^ (1 / (1-m)) := by
  have h := splitPower (div_nonneg hx he.le)
    (rpow_nonneg hy (1 / (1-m))) hm hm1
  rw [← rpow_mul hy, div_mul_cancel₀ _ (sub_pos.mpr hm1).ne', rpow_one] at h
  calc
    _ = e ^ m * ((x / e) ^ m * y) := by
      rw [← mul_assoc, ← Real.mul_rpow he.le (div_nonneg hx he.le), mul_div_cancel₀ x he.ne']
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left h (rpow_nonneg he.le _)).trans (le_of_eq ?_)
      ring

/-- A critical dual bound suffices. G need not tend to zero in its own norm. -/
theorem criticalPair {F : X → ℝ} {G : ℕ → X → ℝ} {B : ℝ}
    (hm : 0 < m) (hm1 : m < 1)
    (hf : Integrable F μ) (hn : ∀ x, 0 ≤ F x) (hg : ∀ n x, 0 ≤ G n x)
    (hi : ∀ n, Integrable (fun x => G n x ^ (1 / (1-m))) μ)
    (ht : ∀ n, Integrable (fun x => F x ^ m * G n x) μ)
    (bound : ∀ n, (∫ x, G n x ^ (1 / (1-m)) ∂μ) ≤ B)
    (point : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F x ^ m * G n x ∂μ) atTop (𝓝 0) := by
  have nonneg : ∀ n x, 0 ≤ F x ^ m * G n x :=
    fun n x => mul_nonneg (rpow_nonneg (hn x) _) (hg n x)
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg (nonneg n)), ?_⟩
  intro b hb
  have small : Tendsto (fun e : ℝ => e ^ m * B) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hm.le).continuousAt (x := (0 : ℝ))).tendsto
    simpa [Real.zero_rpow hm.ne'] using (h.mono_left nhdsWithin_le_nhds).mul_const B
  obtain ⟨e,he,he'⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and (small.eventually (gt_mem_nhds hb))).exists
  change 0 < e at he
  let D := fun x => e ^ m / e * F x
  let v := fun n x => min (F x ^ m * G n x) (D x)
  have hd : Integrable D μ := hf.const_mul _
  have hd0 : ∀ x, 0 ≤ D x :=
    fun x => mul_nonneg (div_nonneg (rpow_nonneg he.le _) he.le) (hn x)
  have hv : ∀ n, Integrable (v n) μ := fun n => (ht n).inf hd
  have lim : Tendsto (fun n => ∫ x, v n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence D
      (fun n => (hv n).aestronglyMeasurable) hd ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (nonneg n x) (hd0 x))]
      exact min_le_right _ _
    · filter_upwards [point] with x hx
      have h := (hx.const_mul (F x ^ m)).min (tendsto_const_nhds (x := D x))
      simpa [v, min_eq_left (hd0 x)] using h
  rw [integral_zero] at lim
  have lt : 0 + e ^ m * B < b := by simpa using he'
  filter_upwards [((lim.add_const (e^m * B)).eventually (gt_mem_nhds lt))] with n hn'
  refine lt_of_le_of_lt ?_ hn'
  calc
    _ ≤ ∫ x, v n x + e ^ m * G n x ^ (1/(1-m)) ∂μ := by
      refine integral_mono (ht n) ((hv n).add ((hi n).const_mul (e^m))) ?_
      intro x
      change F x ^ m * G n x ≤ min (F x ^ m * G n x) (D x) + _
      rw [← min_add_add_right]
      exact le_min (le_add_of_nonneg_right (mul_nonneg (rpow_nonneg he.le _)
        (rpow_nonneg (hg n x) _))) (scaledYoung (hn x) (hg n x) he hm hm1)
    _ ≤ _ := by
      rw [integral_add (hv n) ((hi n).const_mul (e^m)), integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound n) (rpow_nonneg he.le _))

end NonLocalLib.Kernel.Cutoff
