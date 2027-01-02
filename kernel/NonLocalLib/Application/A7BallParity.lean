module

public import NonLocalLib.Application.A7BallWeights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Reflection and the even and odd parts of a test function
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f g : Space → ℝ}

theorem reflection : MeasurePreserving (fun x : Space => -x) μ μ := by
  have hh := (Measure.measurePreserving_neg (volume : Measure Space)).restrict_preimage
    opened.measurableSet
  have he : (fun x : Space => -x) ⁻¹' Ω = Ω := by
    ext x
    simp [Ω]
  rw [he] at hh
  exact hh

theorem reflect_int (f : Space → ℝ) : (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ :=
  reflection.integral_comp (Homeomorph.neg Space).measurableEmbedding f

theorem odd_zero (hf : ∀ x, f (-x) = -f x) : (∫ x, f x ∂μ) = 0 := by
  have h := reflect_int f
  simp_rw [hf,integral_neg] at h
  linarith

def evenPart (f : Space → ℝ) (x : Space) := (f x+f (-x))/2
def oddPart (f : Space → ℝ) (x : Space) := (f x-f (-x))/2

theorem split (f : Space → ℝ) (x) : f x = evenPart f x + oddPart f x := by
  unfold evenPart oddPart
  ring

theorem even_neg (f : Space → ℝ) (x) : evenPart f (-x) = evenPart f x := by
  simp [evenPart,add_comm]

theorem odd_neg (f : Space → ℝ) (x) : oddPart f (-x) = -oddPart f x := by
  unfold oddPart
  rw [neg_neg]
  ring

theorem even_mem (hf : MemLp f 2 μ) : MemLp (evenPart f) 2 μ := by
  unfold evenPart
  simpa only [Pi.add_apply,Function.comp_apply,div_eq_mul_inv,mul_comm (2:ℝ)⁻¹] using
      (hf.add (hf.comp_measurePreserving reflection)).const_mul (2:ℝ)⁻¹

theorem odd_mem (hf : MemLp f 2 μ) : MemLp (oddPart f) 2 μ := by
  unfold oddPart
  simpa only [Pi.sub_apply,Function.comp_apply,div_eq_mul_inv,mul_comm (2:ℝ)⁻¹] using
      (hf.sub (hf.comp_measurePreserving reflection)).const_mul (2:ℝ)⁻¹

theorem integrate_even (hf : MemLp f 2 μ) (hg : Continuous g)
    (he : ∀ x, g (-x) = g x) :
    (∫ x, g x*f x ∂μ) = ∫ x, g x*evenPart f x ∂μ := by
  have hz : (∫ x, g x*oddPart f x ∂μ) = 0 := by
    apply odd_zero
    intro x
    rw [he,odd_neg,mul_neg]
  rw [← add_zero (∫ x, g x*evenPart f x ∂μ),← hz,
    ← integral_add (weight_int (mem_one (even_mem hf)) hg) (weight_int (mem_one (odd_mem hf)) hg)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_add,← split]

theorem integrate_odd (hf : MemLp f 2 μ) (hg : Continuous g)
    (he : ∀ x, g (-x) = -g x) :
    (∫ x, g x*f x ∂μ) = ∫ x, g x*oddPart f x ∂μ := by
  have hz : (∫ x, g x*evenPart f x ∂μ) = 0 := by
    apply odd_zero
    intro x
    rw [he,even_neg,neg_mul]
  rw [← zero_add (∫ x, g x*oddPart f x ∂μ),← hz,
    ← integral_add (weight_int (mem_one (even_mem hf)) hg) (weight_int (mem_one (odd_mem hf)) hg)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_add,← split]

end NonLocalLib.Application.A7.Threshold
