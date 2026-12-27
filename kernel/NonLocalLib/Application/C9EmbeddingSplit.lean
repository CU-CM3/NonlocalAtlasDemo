module

public import NonLocalLib.Application.C9EmbeddingParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise splitting at a height and a radius, with absolute convergence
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


def Controls (s : ℝ) (f u : X → ℝ) : Prop :=
  ∀ x : X, Integrable (fun y => raw s y * ‖f (x-y)‖) ∧
    ‖u x‖ ≤ ∫ y, raw s y * ‖f (x-y)‖

def large (f : X → ℝ) (t : ℝ) (x : X) := if t ≤ ‖f x‖ then ‖f x‖ else 0

def high (s b : ℝ) (f : X → ℝ) (t : ℝ) (x : X) :=
  ∫ y, near s b y * large f t (x-y)

theorem large_meas (hf : Measurable f) (t : ℝ) : Measurable (large f t) :=
  Measurable.ite (measurableSet_le measurable_const hf.norm) hf.norm measurable_const

theorem large_nn (f : X → ℝ) (t : ℝ) (x : X) : 0 ≤ large f t x := by
  unfold large
  split <;> simp

theorem large_le (f : X → ℝ) (t : ℝ) (x : X) : large f t x ≤ ‖f x‖ := by
  unfold large
  split <;> simp

theorem high_nn (s b : ℝ) (f : X → ℝ) (t : ℝ) (x : X) : 0 ≤ high s b f t x :=
  integral_nonneg fun _ => mul_nonneg (near_nn _ _ _) (large_nn _ _ _)

theorem split_value [NeZero n] (hs : 0 < s) (hb : 0 < b) (ht : 0 < t)
    (hf : Measurable f) (h : Controls s f u) (x : X) :
    ‖u x‖ ≤ headMass n s * b^s * t + (∫ y, far s b y * ‖f (x-y)‖) + high s b f t x := by
  obtain ⟨hi,hx⟩ := h x
  have hF : Integrable (fun y => far s b y * ‖f (x-y)‖) := by
    apply hi.mono' ((far_meas _ _).mul (hf.comp (measurable_const.sub measurable_id)).norm).aestronglyMeasurable
    filter_upwards with y
    simp only [Pi.mul_apply,Function.comp_apply,Pi.sub_apply,id_eq]
    rw [Real.norm_of_nonneg (mul_nonneg (far_nn _ _ _) (norm_nonneg _)),split_kernel s b y]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (near_nn _ _ _)) (norm_nonneg _)
  have hL : Integrable (fun y => near s b y * large f t (x-y)) := by
    apply hi.mono' ((near_meas _ _).mul ((large_meas hf t).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
    filter_upwards with y
    simp only [Pi.mul_apply,Function.comp_apply,Pi.sub_apply,id_eq]
    rw [Real.norm_of_nonneg (mul_nonneg (near_nn _ _ _) (large_nn _ _ _)),split_kernel s b y]
    exact mul_le_mul (le_add_of_nonneg_right (far_nn _ _ _)) (large_le _ _ _)
      (large_nn _ _ _) (add_nonneg (near_nn _ _ _) (far_nn _ _ _))
  obtain ⟨hN,he⟩ := near_mass (n:=n) hs hb
  have hsum : Integrable (fun y => near s b y * t + far s b y * ‖f (x-y)‖) :=
    (hN.mul_const t).add hF
  rw [← he,← integral_mul_const,← integral_add (hN.mul_const t) hF,high,
    ← integral_add hsum hL]
  refine hx.trans (integral_mono hi (hsum.add hL) ?_)
  intro y
  have hu : ‖f (x-y)‖ ≤ t + large f t (x-y) := by
    unfold large
    split <;> linarith
  dsimp only
  rw [split_kernel s b y,add_mul]
  linarith [mul_le_mul_of_nonneg_left hu (near_nn s b y)]

end NonLocalLib.Application.C9.Embedding
