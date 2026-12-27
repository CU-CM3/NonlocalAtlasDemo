module

public import NonLocalLib.Application.C9EmbeddingHigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp target exponent from summing all heights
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


variable [NeZero n]

theorem single_height (hs : 0 < s) (hc : r.HolderConjugate a) (hsub : s*r < n)
    (hf : Measurable f) (hi : InP r f) (hn : size r f ≤ 1) (h : Controls s f u)
    (ht : 0 < t) (ha : Integrable (sectionAt r 1 f t))
    (hb : Integrable (sectionAt r 0 (output s r a u) t)) :
    total r 0 (output s r a u) t ≤ headMass n s * total r 1 f t := by
  obtain ⟨hj,he⟩ := high_integral hs (exp_gt hc) ht ha
  rw [← he,← integral_const_mul]
  refine integral_mono hb (hj.const_mul _) ?_
  intro x
  simp only [sectionAt,layer,ite_eq_left (exp_pos hc),sub_zero,Real.rpow_zero,mul_one]
  split
  · rename_i h'
    have hv := Real.rpow_le_rpow ht.le h' (theta_pos hsub).le
    rw [output_power hs hsub,le_div_iff₀' (threshold_pos n hs a)] at hv
    have hw := reaches hs hc hsub hf hi hn h ht x hv
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw
      (show 0 ≤ t^(r-1-theta n s r) by positivity))
    rw [← Real.rpow_add ht,sub_add_cancel]
  exact mul_nonneg (by positivity) (high_nn _ _ _ _ _)

theorem output_pow (hs : 0 < s) (hsub : s*r < n) (a : ℝ) (u : X → ℝ) (x : X) :
    ‖output s r a u x‖ ^ r = ‖u x‖^starP n s r / (threshold n s a)^starP n s r := by
  have he : theta n s r * starP n s r = r := by
    rw [star_eq,mul_div_cancel₀ _ (theta_pos hsub).ne']
  rw [← Real.div_rpow (norm_nonneg _) (threshold_pos _ hs _).le,
    ← output_power hs hsub a u x,← Real.rpow_mul (norm_nonneg _),he]

theorem hls_moment (hs : 0 < s) (hc : r.HolderConjugate a) (hsub : s*r < n)
    (hf : Measurable f) (hi : InP r f) (hn : size r f ≤ 1)
    (hu : Measurable u) (hj : InP (starP n s r) u) (h : Controls s f u) :
    moment (starP n s r) u ≤ r * (headMass n s * (1 / (r-1))) *
      (threshold n s a)^starP n s r := by
  have hx := exp_pos hc
  have hq := hx.trans (star_gt (exp_gt hc) hs hsub)
  have hm : Measurable (output s r a u) := (hu.norm.div_const _).pow_const _
  have hv : InP r (output s r a u) := by
    rw [mem_iff hx hm.aestronglyMeasurable]
    simp_rw [output_pow hs hsub]
    exact ((mem_iff hq hu.aestronglyMeasurable).mp hj).div_const _
  have hh := compare_heights (exp_gt hc) hf hi hm hv
    (fun _ ht => single_height hs hc hsub hf hi hn h ht)
  have hh' : moment r (output s r a u) =
      moment (starP n s r) u / (threshold n s a)^starP n s r := by
    simp only [moment,output_pow hs hsub,integral_div]
  have h1 : moment r f ≤ 1 := by
    rw [moment_size hx hi]
    exact Real.rpow_le_one (size_nn _ _) hn hx.le
  rw [hh'] at hh
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (threshold_pos n hs a) _)).mp
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h1 (sub_pos.mpr (exp_gt hc)).le) (head_nn _ hs)) hx.le)

#print axioms hls_moment

end NonLocalLib.Application.C9.Embedding
