module

public import NonLocalLib.Kernel.CaputoInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Caputo interpolation errors for a power-law initial layer

The first time interval needs no bound on a derivative at zero.
On later intervals, a bound on u'' controls the unweighted error
mass and cancellation reduces the multiplier to a kernel increment.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CaputoInterpolation
open CaputoCell CaputoInitial L1Formula MemoryStep Set MeasureTheory Real

/-- The growth parameter M is explicit. Continuity of the first
derivative is required only at positive times. -/
structure Layer (α T M : ℝ) (u v w : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ M
  value : ContinuousOn u (Icc 0 T)
  slope : ContinuousOn v (Ioc 0 T)
  deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (v s) s
  second : ∀ s ∈ Ioo 0 T, HasDerivAt v (w s) s
  slope_bound : ∀ s ∈ Ioc 0 T, |v s| ≤ M*s^(α-1)
  second_bound : ∀ s ∈ Ioo 0 T, |w s| ≤ M*s^(α-2)

/-- Unnormalized contribution of a single interval. -/
def cell (α t a b : ℝ) (u v : ℝ → ℝ) :=
  ∫ s in Ioc a b, kernel α t s * (v s - CaputoCell.average u a b)

/-- Upper bound for the integrated absolute interpolation error
before multiplication by the kernel, when a > 0. -/
def cost (α M a b : ℝ) := M*a^(α-2)*(b-a)^2

variable {α T M a b t : ℝ} {u v w : ℝ → ℝ}

theorem Layer.restrict (H : Layer α T M u v w) (ha : 0 < a) (hb : b ≤ T) :
    Slice u v a b where
  value := H.value.mono (Icc_subset_Icc ha.le hb)
  slope := H.slope.mono (fun _ hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩)
  deriv s hs := H.deriv s ⟨ha.trans hs.1,hs.2.trans_le hb⟩

theorem Layer.estimate (H : Layer α T M u v w) (ha' : α < 1)
    (h₀ : 0 < a) (hab : a < b) (hb : b ≤ T) {s : ℝ} (hs : s ∈ Icc a b) :
    |v s - CaputoCell.average u a b| ≤ M*a^(α-2)*(b-a) := by
  have hm := H.nonneg
  apply slope_error (w := w) (H.restrict h₀ hb) _ hab (by positivity) _ hs
  · intro y hy
    exact H.second _ ⟨h₀.trans hy.1, hy.2.trans_le hb⟩
  · intro y hy
    exact (H.second_bound _ ⟨h₀.trans hy.1,hy.2.trans_le hb⟩).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos h₀ hy.1.le (by linarith)) hm)

theorem Layer.older (H : Layer α T M u v w) (ha : 0 < α) (ha' : α < 1)
    (h₀ : 0 < a) (hab : a < b) (hbt : b < t) (ht : t ≤ T) :
    |cell α t a b u v| ≤ cost α M a b * (kernel α t b - kernel α t a) := by
  let e := fun s => v s - CaputoCell.average u a b
  have hs := H.restrict h₀ (hbt.le.trans ht)
  have he : ContinuousOn e (Icc a b) := hs.slope.sub continuousOn_const
  have hi : IntervalIntegrable e volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact he
  have h := integrable_product (t := t) ha' hab.le he
  have bound : ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      ‖kernel α t s * e s - kernel α t a * e s‖ ≤
      (kernel α t b - kernel α t a) * (M*a^(α-2)*(b-a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    have hs'' : s ∈ Icc a b := ⟨hs'.1.le, hs'.2⟩
    obtain ⟨l,r⟩ := kernel_bounds ha hbt hs''
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr l)]
    exact mul_le_mul (sub_le_sub_right r _)
      (H.estimate ha' h₀ hab (hbt.le.trans ht) hs'') (abs_nonneg _)
      (sub_nonneg.mpr (l.trans r))
  have e₀ : (∫ s in Ioc a b, e s) = 0 := cancellation hs hab
  have he' := norm_integral_le_of_norm_le_const bound
  rw [integral_sub h.1 (hi.1.const_mul _), integral_const_mul, e₀, mul_zero, sub_zero,
    Real.norm_eq_abs, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hab.le] at he'
  exact he'.trans_eq (by unfold cost; ring)

/-- Endpoint singularity on the final cell is integrated exactly. -/
theorem Layer.last (H : Layer α T M u v w) (ha' : α < 1)
    (h₀ : 0 < a) (hat : a < t) (ht : t ≤ T) :
    |cell α t a t u v| ≤ cost α M a t * (t-a)^(-α)/(1-α) := by
  have h : ∀ᵐ s ∂(volume.restrict (Ioc a t)),
      ‖kernel α t s * (v s - CaputoCell.average u a t)‖ ≤
      kernel α t s * (M*a^(α-2)*(t-a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hk : 0 ≤ kernel α t s := rpow_nonneg (sub_nonneg.mpr hs.2) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (H.estimate ha' h₀ hat ht ⟨hs.1.le,hs.2⟩) hk
  have hi := (integrable_kernel (t := t) (a := a) (b := t) ha').1
  have e := norm_integral_le_of_norm_le (hi.mul_const _) h
  rw [Real.norm_eq_abs, integral_mul_const, mass ha' hat.le, sub_self,
    Real.zero_rpow (sub_pos.mpr ha').ne', sub_zero] at e
  refine e.trans_eq ?_
  unfold cost
  rw [show (t-a)^(1-α) = (t-a)^(-α)*(t-a) by
    rw [show (1:ℝ)-α = -α+1 by ring, Real.rpow_add_one (sub_pos.mpr hat).ne']]
  ring

theorem Layer.first (H : Layer α T M u v w)
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < b) (hbt : b ≤ t) (ht : t ≤ T) :
    |cell α t 0 b u v| ≤ (M + M/α) * factor α * b^α * t^(-α) := by
  have e := hbt.trans ht
  exact first_error ha ha' hb hbt H.nonneg (H.value.mono (Icc_subset_Icc_right e))
    (H.slope.mono (Ioc_subset_Ioc_right e))
    (fun s hs => H.deriv s ⟨hs.1,hs.2.trans_le e⟩)
    (fun s hs => H.slope_bound s ⟨hs.1,hs.2.trans e⟩)

/-- Exact residual identity, including a potentially singular
first slope and last kernel on the same interval. -/
theorem Layer.residual {z : ℕ → ℝ} {n : ℕ}
    (H : Layer α T M u v w) (ha : 0 < α) (ha' : α < 1) (h0 : z 0 = 0)
    (hz : StrictMono z) (ht : z n ≤ T) :
    caputo α (z n) v - difference (weight α z n) (fun i => u (z i)) n =
      (∑ k ∈ Finset.range n, cell α (z n) (z k) (z (k+1)) u v) / Gamma (1-α) := by
  apply residual_of_integrable ha' h0 hz _ u
  intro k hk
  have hb := (hz.monotone hk).trans ht
  rcases Nat.eq_zero_or_pos k with rfl|hk'
  · rw [h0]
    have e := (weighted_prefix ha ha' (h0.symm.le.trans_lt (hz (Nat.succ_pos 0)))
      (hz.monotone hk) H.nonneg (H.slope.mono (Ioc_subset_Ioc_right hb))
      (fun s hs => H.slope_bound s ⟨hs.1, hs.2.trans hb⟩)).1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (h0.symm.le.trans (hz.monotone (Nat.zero_le 1)))).mpr e
  · exact integrable_product ha' (hz (Nat.lt_succ_self k)).le
      (H.restrict (h0.symm.le.trans_lt (hz hk')) hb).slope

#print axioms Layer.older
#print axioms Layer.last
#print axioms Layer.residual

end NonLocalLib.Kernel.CaputoInterpolation
