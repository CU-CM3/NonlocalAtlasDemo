module

public import NonLocalLib.Kernel.L1Formula
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Caputo integration and consistency on one time interval

Handle the singular upper endpoint in the Lebesgue integral. All
derivative hypotheses below concern open intervals. Continuity is
taken up to the endpoints, so no extension across zero is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CaputoCell
open Set MeasureTheory Real Filter

variable {a b x y α M t : ℝ} {u v w : ℝ → ℝ}

/-- First derivative on the interior of a closed interval with
continuous extensions of the function and the derivative. -/
structure Slice (u v : ℝ → ℝ) (a b : ℝ) : Prop where
  value : ContinuousOn u (Icc a b)
  slope : ContinuousOn v (Icc a b)
  deriv : ∀ s ∈ Ioo a b, HasDerivAt u (v s) s

theorem Slice.subinterval (h : Slice u v a b) (hx : a ≤ x) (hy : y ≤ b) :
    Slice u v x y where
  value := h.value.mono (Icc_subset_Icc hx hy)
  slope := h.slope.mono (Icc_subset_Icc hx hy)
  deriv s hs := h.deriv s ⟨hx.trans_lt hs.1, hs.2.trans_le hy⟩

theorem Slice.integrable (h : Slice u v a b) (hab : a ≤ b) :
    IntervalIntegrable v volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact h.slope

/-- A derivative estimate on the full interval gives the
corresponding Lipschitz estimate, including its endpoints. -/
theorem change_of_deriv (hu : ContinuousOn u (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt u (v s) s)
    (bound : ∀ s ∈ Ioo a b, |v s| ≤ M)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |u x-u y| ≤ M * |x-y| := by
  have half {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (h₀ : p < q) :
      |u q-u p| ≤ M * |q-p| := by
    have sub : Ioo p q ⊆ Ioo a b := fun _ hr =>
      ⟨hp.1.trans_lt hr.1, hr.2.trans_le hq.2⟩
    obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope u v h₀
      (hu.mono (Icc_subset_Icc hp.1 hq.2)) (fun r hr => hd r (sub hr))
    have hm := bound s (sub hs)
    rw [e, abs_div] at hm
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h₀.ne'))).mp hm
  rcases lt_trichotomy x y with hlt|heq|hgt
  · rw [abs_sub_comm, abs_sub_comm x]
    exact half hx hy hlt
  · simp [heq]
  · exact half hy hx hgt

/-- The linear interpolant's slope on a cell. -/
def average (u : ℝ → ℝ) (a b : ℝ) : ℝ := (u b-u a)/(b-a)

/-- Uniform cell error from a bound on the second derivative. -/
theorem slope_error (h : Slice u v a b)
    (h' : ∀ s ∈ Ioo a b, HasDerivAt v (w s) s)
    (hab : a < b) (hm : 0 ≤ M) (bound : ∀ s ∈ Ioo a b, |w s| ≤ M)
    (hx : x ∈ Icc a b) :
    |v x - average u a b| ≤ M * (b-a) := by
  obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope u v hab h.value h.deriv
  unfold average
  rw [← e]
  refine (change_of_deriv h.slope h' bound hx ⟨hs.1.le, hs.2.le⟩).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) hm)
  · linarith [hx.1, hs.2]
  · linarith [hx.2, hs.1]

/-- The cell error cancels exactly before multiplication by the
Caputo kernel. -/
theorem cancellation (h : Slice u v a b) (hab : a < b) :
    (∫ s in Ioc a b, v s - average u a b) = 0 := by
  have hi := h.integrable hab.le
  rw [← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le h.value h.deriv hi,
    intervalIntegral.integral_const, smul_eq_mul, average,
    mul_div_cancel₀ _ (sub_pos.mpr hab).ne', sub_self]

/-- Unscaled weakly singular weight for order α. Its value at t
does not affect any of the integrals. -/
def kernel (α t s : ℝ) := (t-s)^(-α)

/-- The pointwise Caputo derivative with time derivative v. -/
def caputo (α t : ℝ) (v : ℝ → ℝ) : ℝ :=
  (∫ s in (0:ℝ)..t, kernel α t s * v s) / Gamma (1-α)

/-- Integrability holds even when b = t. -/
theorem integrable_kernel (ha : α < 1) :
    IntervalIntegrable (kernel α t) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow'
    (a := t-a) (b := t-b) (show -1 < -α by linarith)).comp_sub_left t
  unfold kernel
  simpa only [sub_sub_cancel] using h

/-- Exact mass of the kernel, including the singular terminal cell. -/
theorem mass (ha : α < 1) (hab : a ≤ b) :
    (∫ s in Ioc a b, kernel α t s) =
      ((t-a)^(1-α) - (t-b)^(1-α))/(1-α) := by
  rw [← intervalIntegral.integral_of_le hab]
  unfold kernel
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r^(-α)) t,
    integral_rpow (Or.inl (show -1 < -α by linarith)), show -α + 1 = 1-α by ring]

theorem integrable_product (ha : α < 1) (hab : a ≤ b) (hv : ContinuousOn v (Icc a b)) :
    IntervalIntegrable (fun s => kernel α t s * v s) volume a b := by
  apply (integrable_kernel ha).mul_continuousOn
  rwa [uIcc_of_le hab]

/-- Away from the singularity, use both endpoint values as bounds. -/
theorem kernel_bounds (ha : 0 < α) (hb : b < t) (hx : x ∈ Icc a b) :
    kernel α t x ∈ Icc (kernel α t a) (kernel α t b) := by
  have h₀ := neg_nonpos.mpr ha.le
  exact ⟨rpow_le_rpow_of_nonpos (sub_pos.mpr (hx.2.trans_lt hb))
    (sub_le_sub_left hx.1 _) h₀,
    rpow_le_rpow_of_nonpos (sub_pos.mpr hb) (sub_le_sub_left hx.2 _) h₀⟩

#print axioms slope_error
#print axioms cancellation
#print axioms integrable_kernel
#print axioms mass

open NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep

/-- On an increasing grid, integrating the derivative minus its
piecewise linear interpolant slope gives exactly the difference
between the Caputo integral and the discrete L1 formula. -/
theorem residual_of_integrable {z : ℕ → ℝ} {n : ℕ}
    (ha : α < 1) (h0 : z 0 = 0) (hz : StrictMono z)
    (hi : ∀ i < n, IntervalIntegrable (fun s => kernel α (z n) s * v s)
      volume (z i) (z (i+1))) (u : ℝ → ℝ) :
    caputo α (z n) v - difference (weight α z n) (fun i => u (z i)) n =
      (∑ i ∈ Finset.range n, ∫ s in Ioc (z i) (z (i+1)),
        kernel α (z n) s * (v s - average u (z i) (z (i+1)))) / Gamma (1-α) := by
  have step (i : ℕ) := hz (Nat.lt_succ_self i)
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [h0] at he
  rw [caputo, ← he, difference, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i his
  have h := Finset.mem_range.mp his
  have hl := step i
  have hk := (integrable_kernel (t := z n) (a := z i) (b := z (i+1)) ha).1
  rw [intervalIntegral.integral_of_le hl.le]
  simp_rw [mul_sub]
  rw [integral_sub (hi i h).1 (hk.mul_const _), integral_mul_const, mass ha hl.le]
  have hp := sub_pos.mpr ha
  have hΓ := Gamma_pos_of_pos hp
  have hlen := sub_pos.mpr hl
  rw [weight, show (2:ℝ)-α = 1-α+1 by ring, Gamma_add_one hp.ne', average]
  field_simp

/-- For a continuous slope the product integrability is automatic. -/
theorem residual {z : ℕ → ℝ} {n : ℕ}
    (ha : α < 1) (h0 : z 0 = 0) (hz : StrictMono z)
    (hv : ContinuousOn v (Icc 0 (z n))) (u : ℝ → ℝ) :
    caputo α (z n) v - difference (weight α z n) (fun i => u (z i)) n =
      (∑ i ∈ Finset.range n, ∫ s in Ioc (z i) (z (i+1)),
        kernel α (z n) s * (v s - average u (z i) (z (i+1)))) / Gamma (1-α) := by
  apply residual_of_integrable ha h0 hz _ u
  intro i hi
  apply integrable_product ha (hz (Nat.lt_succ_self i)).le
  refine hv.mono (Icc_subset_Icc ?_ (hz.monotone hi))
  rw [← h0]
  exact hz.monotone (Nat.zero_le _)

#print axioms residual

end NonLocalLib.Kernel.CaputoCell
