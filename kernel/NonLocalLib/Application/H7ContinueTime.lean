module

public import NonLocalLib.Application.H7ContinueCaputo
public import NonLocalLib.Application.H7ContinueEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Restore the time step and normalize (2.8)

Write the history in chronological order, so that lag n−i
corresponds to the nodal value at i+1 on step n+1.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Set MeasureTheory Real Finset NonLocalLib.Kernel.CaputoCell

variable {α τ T μ : ℝ} {u du : ℝ → ℝ} {v : ℕ → ℝ} {n N : ℕ}

def b (α : ℝ) (j : ℕ) :=
  (((j:ℝ)+1)^(1-α)-(j:ℝ)^(1-α)) / Gamma (2-α)

theorem mass_b (ha' : α < 1) (j : ℕ) : Gamma (1-α) * b α j = W α j := by
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  rw [b, W, show 2-α = 1-α+1 by ring, Gamma_add_one (sub_pos.mpr ha').ne']
  field_simp

theorem l1_form (ha' : α < 1)
    (he : b α 0 * v (n+1) + τ^α * (μ * v (n+1)) =
      b α n * v 0 + ∑ i ∈ range n, (b α (n-(i+1))-b α (n-i)) * v (i+1)) :
    L1 α v n + Gamma (1-α) * μ * τ^α * v (n+1) = 0 := by
  have h := congrArg (fun a : ℝ => Gamma (1-α) * a) he
  rw [mul_add, ← mul_assoc, mass_b ha', mul_add, ← mul_assoc _ (b α n), mass_b ha', mul_sum] at h
  have hs : (∑ i ∈ range n, Gamma (1-α) * ((b α (n-(i+1))-b α (n-i)) * v (i+1))) =
      ∑ i ∈ range n, (W α (n-(i+1))-W α (n-i)) * v (i+1) :=
    sum_congr rfl (fun i _ => by rw [← mul_assoc,mul_sub,mass_b ha',mass_b ha'])
  rw [hs] at h
  have ht := sum_range_sub (fun i => W α (n-i)) n
  simp only [Nat.sub_self,Nat.sub_zero] at ht
  rw [L1_rearrange]
  simp only [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, ht]
  linarith only [h]

/-- Both orders are uniform in the eigenvalue, the step size, and the
number of steps. In the second estimate the eigenvalue acts on the data. -/
theorem scalar_time (ha : 0 < α) (ha' : α < 1) (hμ : 0 ≤ μ)
    (hτ : 0 < τ) (hT : τ * (N:ℝ) ≤ T)
    (hc : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ioc 0 T, HasDerivAt u (du t) t)
    (hi : ∀ t ∈ Ioc 0 T, IntervalIntegrable (fun s => kernel α t s * du s) volume 0 t)
    (he : ∀ t ∈ Ioc 0 T, caputo α t du + μ * u t = 0)
    (hv : v 0 = u 0)
    (hstep : ∀ j < N, b α 0 * v (j+1) + τ^α * (μ * v (j+1)) =
      b α j * v 0 + ∑ i ∈ range j, (b α (j-(i+1))-b α (j-i)) * v (i+1))
    (hn : 0 < n) (hn' : n ≤ N) :
    |u (τ*n)-v n| ≤ K α * (τ * (τ*n)^(-1:ℝ)) * |u 0| ∧
    |u (τ*n)-v n| ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * |μ * u 0| := by
  have hm := (mode_of_caputo ha ha' hc hd hi he).dilate ha hτ.le hT
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  have hs := hm.scalar ha ha' (by positivity) (by simpa [dilation] using hv)
    (fun j hj => l1_form ha' (hstep j hj)) hn'
  simp only [dilation,mul_zero] at hs
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_sub_comm]
  constructor
  · refine (mul_le_mul_iff_right₀ hp).mp (hs.1.trans_eq ?_)
    rw [rpow_neg_one]
    field_simp
  · refine (mul_le_mul_iff_right₀ hp).mp (hs.2.trans_eq ?_)
    rw [rpow_sub (mul_pos hτ hp),rpow_one,mul_rpow hτ.le hp.le,abs_mul,abs_of_nonneg hμ]
    field_simp

#print axioms scalar_time

end NonLocalLib.Application.H7Continue
