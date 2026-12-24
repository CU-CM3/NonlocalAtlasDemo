module

public import NonLocalLib.Application.E6StepBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Strict supersolutions on sufficiently fine implicit grids

For an exponent β > 0 and a fixed rate D > 0, a discrete barrier
starts at the known bound B. Its inverse β-th power grows linearly
on the grid, so the bound at a fixed final time loses all dependence
on B. The fineness required of the grid may depend on B.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6StepBarrier
open Set Real Filter Topology E6Mild
open scoped NNReal

variable {β z b B D h : ℝ}

def slope (β : ℝ) := β * (2:ℝ)^(-β-1) / 2

theorem slope_pos (hβ : 0 < β) : 0 < slope β := by unfold slope; positivity

theorem drop (hβ : 0 < β) (hz : 0 < z) (hz' : z ≤ 1) :
    (1+z)^(-β) < 1 - slope β * z := by
  have ha : (1:ℝ) < 1+z := lt_add_of_pos_right _ hz
  have hc : ContinuousOn (fun x : ℝ => x^(-β)) (Icc 1 (1+z)) := by
    intro x hx
    exact (hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le hx.1).ne')).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^(-β))
    (fun x => -β*x^(-β-1)) ha hc
      (fun _ h => hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans h.1).ne'))
  rw [one_rpow,add_sub_cancel_left] at he
  have h₀ := (eq_div_iff hz.ne').mp he
  have h₁ := rpow_le_rpow_of_nonpos (zero_lt_one.trans hx.1)
    (show x ≤ 2 by linarith only [hx.2,hz']) (show -β-1 ≤ 0 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hβ.le) hz.le
  have h₃ : 0 < β * (2:ℝ)^(-β-1) * z := by positivity
  unfold slope
  linarith only [h₀,h₂,h₃]

theorem one_step (hβ : 0 < β) (hb : 0 < b) (hD : 0 < D) (hh : 0 < h)
    (hsmall : h*D*b^β ≤ 1) :
    (b+h*D*b^(1+β))^(-β) < b^(-β) - h*D*slope β := by
  have hz : 0 < h*D*b^β := by positivity
  have he : b+h*D*b^(1+β) = b*(1+h*D*b^β) := by rw [rpow_add hb,rpow_one]; ring
  rw [he,mul_rpow hb.le (by positivity)]
  apply (mul_lt_mul_of_pos_left (drop hβ hz hsmall) (rpow_pos_of_pos hb (-β))).trans_eq
  rw [rpow_neg hb.le]
  have hx := rpow_pos_of_pos hb β
  field_simp

def barrier (β D h B : ℝ) (n : ℕ) :=
  (B^(-β) + (n:ℝ)*h*D*slope β) ^ (-β)⁻¹

theorem base_pos (hβ : 0 < β) (hB : 0 < B) (hD : 0 < D) (hh : 0 < h) (n : ℕ) :
    0 < B^(-β) + (n:ℝ)*h*D*slope β := by
  have hs := slope_pos hβ
  positivity

theorem barrier_pos (hβ : 0 < β) (hB : 0 < B) (hD : 0 < D) (hh : 0 < h) (n : ℕ) :
    0 < barrier β D h B n := rpow_pos_of_pos (base_pos hβ hB hD hh _) _

theorem inverse (hβ : 0 < β) (hB : 0 < B) (hD : 0 < D) (hh : 0 < h) (n : ℕ) :
    (barrier β D h B n)^(-β) = B^(-β) + (n:ℝ)*h*D*slope β :=
  rpow_inv_rpow (base_pos hβ hB hD hh n).le (neg_ne_zero.mpr hβ.ne')

theorem start (hβ : 0 < β) (hB : 0 < B) (D h : ℝ) :
    barrier β D h B 0 = B := by
  simp only [barrier,Nat.cast_zero,zero_mul,add_zero,← rpow_mul hB.le,
    mul_inv_cancel₀ (neg_ne_zero.mpr hβ.ne'),rpow_one]

theorem advance (hβ : 0 < β) (hB : 0 < B) (hD : 0 < D) (hh : 0 < h)
    (hsmall : h*D*B^β ≤ 1) (n : ℕ) :
    barrier β D h B n < barrier β D h B (n+1) +
      h*D*(barrier β D h B (n+1))^(1+β) := by
  have hb := barrier_pos hβ hB hD hh (n+1)
  have hb' : barrier β D h B (n+1) ≤ B := by
    by_contra! h
    have h₁ := rpow_lt_rpow_of_neg hB h (neg_neg_of_pos hβ)
    rw [inverse hβ hB hD hh _] at h₁
    have hs := slope_pos hβ
    exact h₁.not_ge (le_add_of_nonneg_right (by positivity))
  have ht := one_step hβ hb hD hh
    ((mul_le_mul_of_nonneg_left (rpow_le_rpow hb.le hb' hβ.le)
      (mul_pos hh hD).le).trans hsmall)
  by_contra! h
  have h₁ := rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr hβ.le)
  rw [inverse hβ hB hD hh _] at h₁ ht
  rw [Nat.cast_succ] at ht
  linarith only [h₁,ht]

theorem fine (β D B : ℝ) (t : ℝ≥0) :
    ∀ᶠ n in atTop, width t n * D * B^β ≤ 1 := by
  have hw : Tendsto (width t) atTop (𝓝 0) := by
    unfold width
    simpa only [mul_one_div,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t:ℝ)
  have h := (hw.mul_const D).mul_const (B^β)
  rw [zero_mul,zero_mul] at h
  exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hx => hx.le

theorem finish (hβ : 0 < β) (hB : 0 < B) (hD : 0 < D)
    {t : ℝ≥0} (ht : 0 < t) (n : ℕ) :
    barrier β D (width t n) B (n+1) ≤ ((t:ℝ)*D*slope β)^(-β)⁻¹ := by
  have ht' : 0 < (t:ℝ) := ht
  have hs := slope_pos hβ
  unfold barrier
  have he : ((n+1:ℕ):ℝ)*width t n = (t:ℝ) := by
    rw [width,Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
  rw [he]
  exact rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (by positivity))
    (inv_nonpos.mpr (neg_nonpos.mpr hβ.le))

#print axioms advance
#print axioms finish

end NonLocalLib.Application.E6StepBarrier
