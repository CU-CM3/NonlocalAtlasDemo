module

public import NonLocalLib.Application.H9ContinueErrorIntegrated
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Integration for the compatible source and the last Taylor term

Here t is the number of full grid intervals after the first active
node, times τ, and ξτ is the offset of the source before that node.
These estimates apply once t ≥ τ, uniformly in ξ ∈ [0,1].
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

variable {M : Submodule ℂ (E × E)} {ξ : ℝ}

theorem shiftedMoment_cont (k : ℕ) (ξ : ℝ) :
    ContinuousOn (shiftedMoment k ξ) {(1:ℂ)}ᶜ := by
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.mul ((moment_differentiable _).continuousOn.div_const _)

theorem shifted_tail (h : Stable k α cfl β θ) (ht : 0 < τ) (hr : 0 < r)
    (hφ : φ = θ ∨ φ = -θ) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    ‖exp (((τ*ξ:ℝ):ℂ)*point r φ)‖ ≤ 1 := by
  have hcos : Real.cos φ ≤ 0 := by
    have hh := Real.cos_neg_of_pi_div_two_lt_of_lt h.angle
      (h.limit.trans (lt_add_of_pos_right _ Real.pi_div_two_pos))
    rcases hφ with rfl|rfl
    · exact hh.le
    · rw [Real.cos_neg]
      exact hh.le
  rw [point_exp_norm,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le hξ.1)
    (mul_nonpos_of_nonneg_of_nonpos hr.le hcos)

theorem impulse_tail (h : Stable k α cfl β θ) (hm : sectorial M) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ r φ ξ : ℝ, 0 < τ → 0 < r → (φ = θ ∨ φ = -θ) →
      ξ ∈ Icc (0:ℝ) 1 →
      ‖shiftedExact M k α τ ξ (point r φ)‖ ≤ C * r^(-(k:ℝ)-α) ∧
      ‖waveExact M k α τ ξ (point r φ)‖ ≤ C * r^(1-k-α) := by
  obtain ⟨C,hC,h₁⟩ := continuous_mode_bound h hm
  refine ⟨C,hC,fun τ r φ ξ ht hr hφ hξ => ?_⟩
  have hθ := Real.pi_div_two_pos.trans h.angle
  have ha : |φ| ≤ θ := by rcases hφ with rfl|rfl <;> simp [abs_of_pos hθ]
  have hu : ‖shiftedExact M k α τ ξ (point r φ)‖ ≤ C * r^(-(k:ℝ)-α) := by
    rw [shiftedExact,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (shifted_tail h ht hr hφ hξ)).trans
      (h₁ k r φ hr ha)
  refine ⟨hu,?_⟩
  rw [waveExact,norm_smul,point_norm hr.le]
  refine (mul_le_mul_of_nonneg_left hu hr.le).trans_eq ?_
  rw [show (1:ℝ)-k-α=1+(-(k:ℝ)-α) by ring,Real.rpow_add hr,Real.rpow_one]
  ring

variable [CompleteSpace E]

theorem shifted_cont (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (ht : 0 < τ) (hs : smallStep M α cfl a τ) (ξ : ℝ) :
    ContinuousOn (shiftedDiscrete M k α τ ξ) (truncatedPoints τ θ) ∧
    ContinuousOn (shiftedExact M k α τ ξ) (sectorPoints θ) :=
  ⟨discrete_cont h hm ha hb ht hs k (shiftedMoment_cont k ξ),
    (continuousOn_const.mul continuousOn_id).cexp.smul (exact_cont h hm k)⟩

theorem wave_cont (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (ht : 0 < τ) (hs : smallStep M α cfl a τ) (ξ : ℝ) :
    ContinuousOn (waveImpulse M k α τ ξ) (truncatedPoints τ θ) ∧
    ContinuousOn (waveExact M k α τ ξ) (sectorPoints θ) := by
  obtain ⟨hu,hv⟩ := shifted_cont h hm ha hb ht hs ξ
  exact ⟨((symbol_diff k τ).continuous.comp (disk_cont τ)).continuousOn.smul hu,
    continuousOn_id.smul hv⟩

theorem integrated_shift (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ t ξ : ℝ, 0 < τ → τ ≤ t →
      smallStep M α cfl a τ → ξ ∈ Icc (0:ℝ) 1 →
      ‖finiteContour t t⁻¹ (cutoffRadius τ θ) θ (shiftedDiscrete M k α τ ξ) -
        fullContour t t⁻¹ θ (shiftedExact M k α τ ξ)‖ ≤ C * τ^k * t^(α-1) := by
  obtain ⟨C,hC,h₁⟩ := shifted_operator h hm ha hb
  obtain ⟨D,_,h₂⟩ := impulse_tail h hm
  refine ⟨integratedCost θ (1-α) C D,integratedCost_pos _ _ _ _,fun τ t ξ ht hτ hs hξ => ?_⟩
  obtain ⟨hu,hv⟩ := shifted_cont h hm ha hb ht hs ξ
  have g := h.grid ht hτ
  rw [show α-1 = -(1-α) by ring]
  apply integrate_at g hC hu hv
  · intro r φ hr hp
    rw [show 1-α-1 = -α by ring]
    exact h₁ _ _ _ _ ht hr hp hs hξ
  · intro r φ hr hφ
    rw [show 1-α-1-k = -(k:ℝ)-α by ring]
    exact (h₂ _ _ _ _ ht ((g.radius.trans_le g.ray).trans hr) hφ hξ).1

theorem integrated_wave (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ t ξ : ℝ, 0 < τ → τ ≤ t →
      smallStep M α cfl a τ → ξ ∈ Icc (0:ℝ) 1 →
      ‖finiteContour t t⁻¹ (cutoffRadius τ θ) θ (waveImpulse M k α τ ξ) -
        fullContour t t⁻¹ θ (waveExact M k α τ ξ)‖ ≤ C * τ^k * t^(α-2) := by
  obtain ⟨C,hC,h₁⟩ := shifted_wave_operator h hm ha hb
  obtain ⟨D,_,h₂⟩ := impulse_tail h hm
  refine ⟨integratedCost θ (2-α) C D,integratedCost_pos _ _ _ _,fun τ t ξ ht hτ hs hξ => ?_⟩
  obtain ⟨hu,hv⟩ := wave_cont h hm ha hb ht hs ξ
  have g := h.grid ht hτ
  rw [show α-2 = -(2-α) by ring]
  apply integrate_at g hC hu hv
  · intro r φ hr hp
    rw [show 2-α-1=1-α by ring]
    exact h₁ _ _ _ _ ht hr hp hs hξ
  · intro r φ hr hφ
    rw [show 2-α-1-k=1-(k:ℝ)-α by ring]
    exact (h₂ _ _ _ _ ht ((g.radius.trans_le g.ray).trans hr) hφ hξ).2

#print axioms integrated_shift
#print axioms integrated_wave

end NonLocalLib.Application.H9Continue
