module

public import NonLocalLib.Application.P5SignedLimit
public import NonLocalLib.Application.P5Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P5 · Compactness of the restricted perturbation convolution

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Theorem 3.4, p. 14. Prove compactness from the integral pairing
itself, including sign-changing L¹ profiles. No compactness assumption
is made on the convolution or on the leading solver.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open BoundedAverage
variable {a : ℝ → ℝ} {M N : ℝ}

open Metric

variable {W : Submodule ℝ (H Ω)}

theorem signed_compact [IsFiniteMeasure (fieldMeasure Ω)]
    (hm : Measurable a) (hi : Integrable (profile (d:=d) a) volume)
    (C : H Ω →L[ℝ] W)
    (hC : ∀ u (v : W), ⟪v,C u⟫ = 2 * ∫ p, mixedDensity a (v : H Ω) u p ∂both Ω) :
    IsCompactOperator C := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    C.toLinearMap (show (0:ℝ) < 1 from zero_lt_one)).mpr
  refine ⟨_,?_,Subset.rfl⟩
  rw [isCompact_iff_isSeqCompact]
  intro z hz
  choose u hu he using hz
  have hn : ∀ n, ‖u n‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hu
  obtain ⟨w,φ,hφ,hw,ht⟩ := Trajectory.weak_subsequence u hn
  refine ⟨C w,⟨w,by rwa [mem_closedBall,dist_zero_right],rfl⟩,φ,hφ,?_⟩
  let g (n : ℕ) := u (φ n) - w
  have h₁ (n : ℕ) : ‖g n‖ ≤ 1+1 := (norm_sub_le _ _).trans (add_le_add (hn _) hw)
  have h₂ : WeakZero g := by
    intro y
    simp only [g,inner_sub_left]
    simpa only [sub_self] using (ht y).sub_const ⟪w,y⟫
  have hb (n : ℕ) : ‖(C (g n) : H Ω)‖ ≤ ‖C‖ * (1+1) :=
    (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h₁ n) (norm_nonneg _))
  have hl := (signed_limit hm hi h₁ h₂ hb).const_mul 2
  have hsq : Tendsto (fun n => ‖C (g n)‖ ^ 2) atTop (𝓝 0) := by
    rw [mul_zero] at hl
    exact hl.congr' <| Eventually.of_forall fun n =>
      (hC (g n) (C (g n))).symm.trans (real_inner_self_eq_norm_sq _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => ‖C (g n)‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
  apply hlim.congr'
  filter_upwards with n
  simp only [g,map_sub,Function.comp_apply,← he]
  rfl

#print axioms signed_compact

end NonLocalLib.Application.P5
