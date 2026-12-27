module

public import NonLocalLib.Application.C9EmbeddingEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneity including the zero source, without any inverse lower bound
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


theorem scale_norm (r b : ℝ) (f : X → ℝ) :
    size r (b • f) = |b| * size r f := by
  rw [size,size,eLpNorm_const_smul,ENNReal.toReal_mul]
  simp

theorem Controls.smul (h : Controls s f u) (b : ℝ) : Controls s (b • f) (b • u) := by
  intro x
  obtain ⟨hi,hx⟩ := h x
  have he : (fun y => raw s y * ‖(b • f) (x-y)‖) =
      fun y => ‖b‖ * (raw s y * ‖f (x-y)‖) := by
    funext y
    rw [Pi.smul_apply,norm_smul,mul_left_comm]
  rw [he,integral_const_mul,Pi.smul_apply,norm_smul]
  exact ⟨hi.const_mul _,mul_le_mul_of_nonneg_left hx (norm_nonneg _)⟩

theorem extend_normalized {q : ℝ} (hi : InP r f) (hj : InP q u) (hf : Measurable f)
    (hu : Measurable u) (h : Controls s f u) (C : ℝ)
    (he : ∀ g v : X → ℝ, InP r g → InP q v → Measurable g → Measurable v →
      Controls s g v → size r g ≤ 1 → size q v ≤ C) :
    size q u ≤ C * size r f := by
  have hh : Tendsto (fun b : ℝ => C*b) (𝓝[>] (size r f)) (𝓝 (C*size r f)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : 0 < b := (size_nn r f).trans_lt hb
  have hv := he (b⁻¹ • f) (b⁻¹ • u) (hi.const_smul _) (hj.const_smul _)
    (measurable_const.smul hf) (measurable_const.smul hu) (h.smul _) (by
      rw [scale_norm,abs_of_pos (inv_pos.mpr hb'),inv_mul_le_iff₀ hb',mul_one]
      exact le_of_lt hb)
  rw [scale_norm,abs_of_pos (inv_pos.mpr hb'),inv_mul_le_iff₀ hb',mul_comm b] at hv
  exact hv

theorem hls_bound [NeZero n] (hs : 0 < s) (hr : 1 < r) (hsub : s*r < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f u : X → ℝ, InP r f → InP (starP n s r) u →
      Measurable f → Measurable u → Controls s f u → size (starP n s r) u ≤ C * size r f := by
  let a := r/(r-1)
  let q := starP n s r
  let A := r * (headMass n s * (1 / (r-1))) * (threshold n s a)^q
  have hq : 0 < q := one_pos.trans (hr.trans (star_gt hr hs hsub))
  refine ⟨A^q⁻¹ + 1, by
    have ha : 0 ≤ A := by
      have := head_nn n hs
      have := threshold_pos n hs a
      have := sub_pos.mpr hr
      unfold A
      positivity
    positivity,?_⟩
  intro f u hi hj hf hu h
  apply extend_normalized hi hj hf hu h
  intro g v hg hv hm hn he h1
  have hmom : moment q v ≤ A := hls_moment hs (conj_ex hr) hsub hm hg h1 hn hv he
  rw [size_moment hq hv]
  exact (Real.rpow_le_rpow (moment_nn _ _) hmom (by positivity)).trans (by linarith)

end NonLocalLib.Application.C9.Embedding
