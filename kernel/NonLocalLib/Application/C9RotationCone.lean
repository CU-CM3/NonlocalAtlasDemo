module

public import NonLocalLib.Application.C9DirichletTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing moments from one-sided Fourier support
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

variable {d : Space n}

def Positive (d : X) (z : X → ℂ) : Prop := ∀ x, ⟪x,d⟫ < 0 → z x = 0

theorem Positive.conv (hz : Positive d z) (hw : Positive d w) :
    Positive d (convolution z w (ContinuousLinearMap.mul ℂ ℂ) volume) := by
  intro x hx
  unfold convolution
  refine integral_eq_zero_of_ae ?_
  filter_upwards with y
  by_cases hy : ⟪y,d⟫ < 0
  · simp [hz y hy]
  have h : ⟪x-y,d⟫ < 0 := by rw [inner_sub_left]; linarith
  simp [hw _ h]

theorem Positive.power (hz : Positive d z) (hi : Integrable z) {m : ℕ} (hm : 1 ≤ m) :
    ∃ w : X → ℂ, Integrable w ∧ Positive d w ∧ 𝓕 w = fun x => 𝓕 z x ^ m := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨z,hi,hz,by simp⟩
  | succ m hm ih =>
    obtain ⟨w,h1,h2,h3⟩ := ih
    refine ⟨_,h1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hi,h2.conv hz,?_⟩
    funext x
    rw [Real.fourier_mul_convolution_eq h1 hi,h3,pow_succ]

theorem Positive.zero (hd : d ≠ 0) (hz : Positive d z) (hi : Integrable z)
    (hf : Integrable (𝓕 z)) : (∫ x, 𝓕 z x) = 0 := by
  have hc : Continuous (𝓕 (𝓕 z)) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have ha : Tendsto (fun t : ℝ => 𝓕 (𝓕 z) (t • d)) (𝓝[>] 0) (𝓝 (𝓕 (𝓕 z) 0)) := by
    have hm : Continuous (fun t : ℝ => 𝓕 (𝓕 z) (t • d)) := hc.comp (continuous_id.smul continuous_const)
    simpa [ContinuousWithinAt] using hm.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)
  have he : (fun t : ℝ => 𝓕 (𝓕 z) (t • d)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : ⟪-(t • d),d⟫ < 0 := by
      rw [inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      have : 0 < t := ht
      exact neg_neg_of_pos (by have := norm_pos_iff.mpr hd; positivity)
    have hh : z =ᶠ[𝓝 (-(t • d))] fun _ => 0 := by
      filter_upwards [((continuous_id.inner continuous_const).continuousAt.eventually
        (gt_mem_nhds h))] with x hx
      exact hz x hx
    have eq := hi.fourierInv_fourier_eq hf (continuousAt_const.congr hh.symm)
    rw [Real.fourierInv_eq_fourier_neg,neg_neg,hz _ h] at eq
    exact eq
  have h := tendsto_nhds_unique (ha.congr' he) tendsto_const_nhds
  rw [← phaseIntegral] at h
  simpa [phase] using h

end NonLocalLib.Application.C9.Rotation
