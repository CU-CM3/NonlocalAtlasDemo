module

public import NonLocalLib.Application.H9ContinueErrorLag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The pointwise impulse error for every positive lag

This includes the source cell meeting the observation time. No
initial error estimate or compatible convolution bound is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {ξ T D : ℝ}

omit [NormedSpace ℂ E] in
theorem last_cell {P Q : E} (ht : 0 < T) (hτ : T ≤ τ)
    (hq : q ≤ 0) (hC : 0 < C) (hD : 0 < D)
    (hp : ‖P‖ ≤ C * τ^k * τ^q) (hh : ‖Q‖ ≤ D * T^((k:ℝ)+q)) :
    ‖P-Q‖ ≤ (C+D)*τ^k*T^q := by
  have hs := ht.trans_le hτ
  rw [Real.rpow_add ht,Real.rpow_natCast,← mul_assoc] at hh
  rw [add_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht hτ hq)
      (by positivity)))
    (hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le hτ k) hD.le) (by positivity))))

def numericalPulse (M : Submodule ℂ (E × E)) (k : ℕ) (α θ τ T ξ : ℝ) :=
  if T < τ then (τ:ℂ)⁻¹ • firstImpulse M k α τ ξ
  else finiteContour (T-τ*ξ) T⁻¹ (cutoffRadius τ θ) θ (shiftedDiscrete M k α τ ξ)

def numericalWave (M : Submodule ℂ (E × E)) (k : ℕ) (α θ τ T ξ : ℝ) :=
  if T < τ then (τ:ℂ)⁻¹ • firstWave M k α τ ξ
  else finiteContour (T-τ*ξ) T⁻¹ (cutoffRadius τ θ) θ (waveImpulse M k α τ ξ)

def exactPulse (M : Submodule ℂ (E × E)) (k : ℕ) (α θ T : ℝ) :=
  fullContour T T⁻¹ θ (continuousMode M k α)

def exactWave (M : Submodule ℂ (E × E)) (k : ℕ) (α θ T : ℝ) :=
  fullContour T T⁻¹ θ (derivativeMode M k α)

variable [CompleteSpace E]

theorem pulse_order (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (hα : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ T ξ : ℝ, 0 < τ → 0 < T → smallStep M α cfl a τ →
      ξ ∈ Icc (0:ℝ) 1 →
      ‖numericalPulse M k α θ τ T ξ - exactPulse M k α θ T‖ ≤ C*τ^k*T^(α-1) := by
  obtain ⟨B,hB,h₁⟩ := first_bound h.order h.pos (hα.trans (by norm_num)) hm
  obtain ⟨D,hD,h₂⟩ := continuous_initial h hm k
  obtain ⟨C,hC,h₃⟩ := shifted_operator h hm ha hb
  obtain ⟨L,_,h₄⟩ := continuous_mode_bound h hm
  let A := max (B+D) (lagCost θ (1-α) C L)
  have hA : 0 < A := (add_pos hB hD).trans_le (le_max_left _ _)
  refine ⟨A,hA,fun τ T ξ ht hT hs hξ => ?_⟩
  unfold numericalPulse exactPulse
  split_ifs with hx
  · have hu := h₂ T hT
    rw [show α+k-1 = (k:ℝ)+(α-1) by ring] at hu
    refine (last_cell hT hx.le (sub_nonpos.mpr hα.le) hB hD (h₁ _ _ ht hξ).1 hu).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg ht.le _)) (by positivity)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right (B+D) (lagCost θ (1-α) C L)) (pow_nonneg ht.le k))
        (Real.rpow_pos_of_pos hT (α-1)).le)
    rw [show α-1 = -(1-α) by ring]
    apply lag_estimate h ht (le_of_not_gt hx) hξ hC
      (shifted_cont h hm ha hb ht hs ξ).1 (exact_cont h hm k)
    · intro r φ hr hp
      rw [show 1-α-1 = -α by ring]
      exact h₃ _ _ _ _ ht hr hp hs hξ
    · intro r φ hr hφ
      rw [show 1-α-1-k = -(k:ℝ)-α by ring]
      exact h₄ _ _ _ hr hφ

theorem wave_pulse_order (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ T ξ : ℝ, 0 < τ → 0 < T → smallStep M α cfl a τ →
      ξ ∈ Icc (0:ℝ) 1 →
      ‖numericalWave M k α θ τ T ξ - exactWave M k α θ T‖ ≤ C*τ^k*T^(α-2) := by
  obtain ⟨B,hB,h₁⟩ := first_bound h.order h.pos hα hm
  obtain ⟨D,hD,h₂⟩ := derivative_initial h hm
  obtain ⟨C,hC,h₃⟩ := shifted_wave_operator h hm ha hb
  obtain ⟨L,_,h₄⟩ := continuous_mode_bound h hm
  let A := max (B+D) (lagCost θ (2-α) C L)
  have hA : 0 < A := (add_pos hB hD).trans_le (le_max_left _ _)
  refine ⟨A,hA,fun τ T ξ ht hT hs hξ => ?_⟩
  unfold numericalWave exactWave
  split_ifs with hx
  · have hu := h₂ T hT
    rw [show α+k-2 = (k:ℝ)+(α-2) by ring] at hu
    refine (last_cell hT hx.le (sub_nonpos.mpr hα.le) hB hD (h₁ _ _ ht hξ).2 hu).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg ht.le _)) (by positivity)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right (B+D) (lagCost θ (2-α) C L)) (pow_nonneg ht.le k))
        (Real.rpow_pos_of_pos hT (α-2)).le)
    rw [show α-2 = -(2-α) by ring]
    have hd : ContinuousOn (derivativeMode M k α) (sectorPoints θ) :=
      continuousOn_id.smul (exact_cont h hm k)
    apply lag_estimate h ht (le_of_not_gt hx) hξ hC (wave_cont h hm ha hb ht hs ξ).1 hd
    · intro r φ hr hp
      have he : advanced τ ξ (derivativeMode M k α) (point r φ) =
          waveExact M k α τ ξ (point r φ) := by
        rw [advanced,derivativeMode,waveExact,shiftedExact,smul_comm]
      rw [he,show 2-α-1 = 1-α by ring]
      exact h₃ _ _ _ _ ht hr hp hs hξ
    · intro r φ hr hφ
      rw [derivativeMode,norm_smul,point_norm hr.le]
      refine (mul_le_mul_of_nonneg_left (h₄ k r φ hr hφ) hr.le).trans_eq ?_
      rw [show 2-α-1-k = 1+(-(k:ℝ)-α) by ring,Real.rpow_add hr,Real.rpow_one]
      ring

#print axioms pulse_order
#print axioms wave_pulse_order

end NonLocalLib.Application.H9Continue
