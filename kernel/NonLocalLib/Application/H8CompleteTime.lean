module

public import NonLocalLib.Kernel.CaputoCell
public import NonLocalLib.Application.H8Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Caputo consistency with the actual L1 formula

Stynes, O'Riordan and Gracia (2017), (3.2), (3.3b), (3.5),
PDF pp. 7–8. Specialize the cell estimates to a uniform grid.
The singular final interval is included, also when n = 1.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete
open NonLocalLib.Kernel.CaputoCell NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep
open Set MeasureTheory Real

variable {τ T M α : ℝ} {n N : ℕ} {u v w : ℝ → ℝ}

/-- Uniform coordinate used on both axes. -/
def node (τ : ℝ) (i : ℕ) : ℝ := (i:ℝ)*τ

@[simp] theorem node_zero (τ : ℝ) : node τ 0 = 0 := by simp [node]

theorem node_succ (τ : ℝ) (i : ℕ) : node τ (i+1) = node τ i + τ := by
  simp [node, add_mul]

theorem node_step (τ : ℝ) (i : ℕ) : node τ (i+1) - node τ i = τ := by
  rw [node_succ, add_sub_cancel_left]

theorem node_mono (hτ : 0 < τ) : StrictMono (node τ) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hτ

theorem node_end (hN : 0 < N) : node (T/N) N = T := by
  exact mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity)

/-- Consistency before division by Γ(1−α). Verify the measure,
slope, mean-zero and kernel hypotheses of the cell estimate. -/
theorem cell_residual (ha : 0 < α) (ha' : α < 1) (hτ : 0 < τ) (hm : 0 ≤ M)
    (hu : Slice u v 0 (node τ (n+1))) (hv : Slice v w 0 (node τ (n+1)))
    (bound : ∀ s ∈ Icc 0 (node τ (n+1)), |w s| ≤ M) :
    |∑ i ∈ Finset.range (n+1), ∫ s in Ioc (node τ i) (node τ (i+1)),
      kernel α (node τ (n+1)) s * (v s - average u (node τ i) (node τ (i+1)))| ≤
      M * (1+(1-α)⁻¹) * τ^(2-α) := by
  let z := node τ
  let t := z (n+1)
  let μ := fun i => volume.restrict (Ioc (z i) (z (i+1)))
  let E := fun i s => v s - average u (z i) (z (i+1))
  let W := fun _ : ℕ => kernel α t
  let K := fun i => kernel α t (z i)
  let _ : ∀ i, IsFiniteMeasure (μ i) := fun i => by unfold μ; infer_instance
  have hz : StrictMono z := node_mono hτ
  have step (i : ℕ) := hz (Nat.lt_succ_self i)
  have lo (i : ℕ) : 0 ≤ z i := (node_zero τ).symm.le.trans (hz.monotone (Nat.zero_le i))
  have up (i : ℕ) (hi : i ≤ n) : z (i+1) ≤ t := hz.monotone (Nat.succ_le_succ hi)
  have ec (i : ℕ) (hi : i ≤ n) : ContinuousOn (E i) (Icc (z i) (z (i+1))) :=
    (hu.subinterval (lo i) (up i hi)).slope.sub continuousOn_const
  have ae (i : ℕ) : ∀ᵐ s ∂(μ i), s ∈ Icc (z i) (z (i+1)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc
      (a := z i) (b := z (i+1)))] with s hs
    exact ⟨hs.1.le, hs.2⟩
  apply H8Uniform.truncation (α := α) n μ E W K hτ hm
  · exact rpow_nonneg (sub_nonneg.mpr (hz.monotone (Nat.zero_le (n+1)))) _
  · unfold K kernel t z
    rw [node_step]
  · intro i _
    unfold μ
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (step i).le]
    exact node_step τ i
  · intro i hi
    filter_upwards [ae i] with s hs
    rw [Real.norm_eq_abs]
    have h := slope_error (hu.subinterval (lo i) (up i hi))
      (hv.subinterval (lo i) (up i hi)).deriv (step i) hm
      (fun s hs => bound s (Icc_subset_Icc (lo i) (up i hi) ⟨hs.1.le,hs.2.le⟩)) hs
    exact h.trans_eq (congrArg (M*·) (node_step τ i))
  · intro i hi
    have h : IntervalIntegrable (E i) volume (z i) (z (i+1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (step i).le]
      exact ec i hi.le
    exact h.1
  · intro i hi
    exact cancellation (hu.subinterval (lo i) (up i hi.le)) (step i)
  · intro i hi
    filter_upwards [ae i] with s hs
    exact kernel_bounds ha (hz (Nat.succ_lt_succ hi)) hs
  · intro i hi
    exact (integrable_product (t := t) ha' (step i).le (ec i hi.le)).1
  · exact (integrable_kernel (t := t) (a := z n) (b := z (n+1)) ha').1
  · filter_upwards [ae n] with s hs
    exact rpow_nonneg (sub_nonneg.mpr hs.2) _
  · unfold W μ t z
    rw [mass ha' (step n).le, node_step, sub_self, Real.zero_rpow (sub_pos.mpr ha').ne',
      sub_zero]

/-- Equation (3.3b) with an explicit constant depending only on
the time regularity bound M and the fixed order α. -/
theorem time_error (ha : 0 < α) (ha' : α < 1) (hτ : 0 < τ) (hn : 0 < n)
    (hm : 0 ≤ M) (hu : Slice u v 0 (node τ n)) (hv : Slice v w 0 (node τ n))
    (bound : ∀ s ∈ Icc 0 (node τ n), |w s| ≤ M) :
    |difference (weight α (node τ) n) (fun i => u (node τ i)) n -
      caputo α (node τ n) v| ≤ (M * (1+(1-α)⁻¹) / Gamma (1-α)) * τ^(2-α) := by
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  rw [abs_sub_comm, residual ha' (node_zero τ) (node_mono hτ) hu.slope u,
    abs_div, abs_of_pos hg, div_mul_eq_mul_div]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact div_le_div_of_nonneg_right (cell_residual ha ha' hτ hm hu hv bound) hg.le

#print axioms time_error

end NonLocalLib.Application.H8Complete
