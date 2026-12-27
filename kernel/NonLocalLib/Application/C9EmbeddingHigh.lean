module

public import NonLocalLib.Application.C9EmbeddingThreshold
public import NonLocalLib.Application.C9EmbeddingLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact L1 convolution cost of the large near-field part at one height
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem section_large (hr : 1 < r) (t : ℝ) (f : X → ℝ) :
    sectionAt r 1 f t = fun x => t^(r-1-1) * large f t x := by
  funext x
  simp only [sectionAt,layer,ite_eq_left hr,large,Real.rpow_one,mul_ite,mul_zero]

theorem high_integral [NeZero n] (hs : 0 < s) (hr : 1 < r) (ht : 0 < t)
    (hi : Integrable (sectionAt r 1 f t)) :
    Integrable (high s (cutoff n r t) f t) ∧
    t^(r-1-theta n s r) * (∫ x, high s (cutoff n r t) f t x) =
      headMass n s * total r 1 f t := by
  have hb : 0 < cutoff n r t := by unfold cutoff; positivity
  obtain ⟨hk,he⟩ := near_mass (n:=n) hs hb
  have hf : Integrable (large f t) := by
    apply (hi.const_mul (t^(r-1-1))⁻¹).congr
    filter_upwards with x
    rw [section_large hr,inv_mul_cancel_left₀ (by positivity)]
  let B := ContinuousLinearMap.mul ℝ ℝ
  have h : (∫ x, high s (cutoff n r t) f t x) =
      (∫ x : X, near s (cutoff n r t) x) * ∫ y, large f t y :=
    integral_convolution B hk hf
  refine ⟨hk.integrable_convolution B hf,?_⟩
  rw [h,he,near_scale ht,total,section_large hr,integral_const_mul]
  have e : t^(r-1-theta n s r) * t^(theta n s r-1) = t^(r-1-1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [← e]
  ring

def output (s r a : ℝ) (u : X → ℝ) (x : X) :=
  (‖u x‖ / threshold n s a)^((theta n s r)⁻¹)

theorem output_nn (hs : 0 < s) (r a : ℝ) (u : X → ℝ) (x : X) :
    0 ≤ output s r a u x := Real.rpow_nonneg (div_nonneg (norm_nonneg _)
      (threshold_pos _ hs _).le) _

theorem output_power [NeZero n] (hs : 0 < s) (h : s*r < n) (a : ℝ)
    (u : X → ℝ) (x : X) : ‖output s r a u x‖^(theta n s r) =
      ‖u x‖ / threshold n s a := by
  rw [Real.norm_of_nonneg (output_nn hs _ _ _ _),output,
    Real.rpow_inv_rpow (div_nonneg (norm_nonneg _) (threshold_pos _ hs _).le)
      (theta_pos h).ne']

end NonLocalLib.Application.C9.Embedding
