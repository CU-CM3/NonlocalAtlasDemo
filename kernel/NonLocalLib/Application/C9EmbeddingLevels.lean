module

public import NonLocalLib.Application.C9EmbeddingParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration over input heights for arbitrary measurable functions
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


local notation "dt" => (volume.restrict (Ioi (0:ℝ)))

def sectionAt (r a : ℝ) (f : X → ℝ) (t : ℝ) (x : X) := layer r a ‖f x‖ t

def total (r a : ℝ) (f : X → ℝ) (t : ℝ) := ∫ x, sectionAt r a f t x

theorem by_height (hr : 0 < r) (ha : 0 ≤ a) (hlt : a < r)
    (hf : Measurable f) (hi : InP r f) :
    Integrable (total r a f) dt ∧
    (∫ t, total r a f t ∂dt) = moment r f / (r-a) ∧
    ∀ᵐ t ∂dt, Integrable (sectionAt r a f t) := by
  have hm : Measurable (Function.uncurry (sectionAt r a f)) := by
    have hv := (hf.comp (measurable_snd (α:=ℝ))).norm
    unfold Function.uncurry sectionAt layer
    simp only [ite_eq_left hlt]
    exact Measurable.ite (measurableSet_le measurable_fst hv)
      (measurable_fst.pow_const _ |>.mul (hv.pow_const _)) measurable_const
  have hj : Integrable (Function.uncurry (sectionAt r a f)) ((dt).prod volume) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => layer_int hr ha hlt.ne (norm_nonneg (f x)),?_⟩
    apply (((mem_iff hr hf.aestronglyMeasurable).mp hi).div_const |r-a|).congr
    filter_upwards with x
    refine Eq.trans (layer_value hr ha hlt.ne (norm_nonneg _)).symm ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact (Real.norm_of_nonneg (layer_pos r a (norm_nonneg (f x)) (le_of_lt ht))).symm
  refine ⟨hj.integral_prod_left,?_,hj.prod_right_ae⟩
  unfold total
  rw [integral_integral_swap hj]
  simp only [sectionAt,layer_value hr ha hlt.ne (norm_nonneg _),moment,integral_div,
    abs_of_pos (sub_pos.mpr hlt)]

theorem compare_heights (hr : 1 < r) (hf : Measurable f) (hi : InP r f)
    (hu : Measurable u) (hj : InP r u)
    (h : ∀ t : ℝ, 0 < t → Integrable (sectionAt r 1 f t) →
      Integrable (sectionAt r 0 u t) → total r 0 u t ≤ C * total r 1 f t) :
    moment r u ≤ r * (C * (moment r f / (r-1))) := by
  have hp := one_pos.trans hr
  obtain ⟨ia,ea,ha⟩ := by_height hp zero_le_one hr hf hi
  obtain ⟨ib,eb,hb⟩ := by_height hp le_rfl hp hu hj
  have h' : (∫ t, total r 0 u t ∂dt) ≤ ∫ t, C * total r 1 f t ∂dt := by
    refine integral_mono_ae ib (ia.const_mul C) ?_
    filter_upwards [ha,hb,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t hx hy ht
    exact h t ht hx hy
  rw [integral_const_mul,ea,eb,sub_zero,div_le_iff₀ hp,mul_comm _ r] at h'
  exact h'

end NonLocalLib.Application.C9.Embedding
