module

public import NonLocalLib.Application.C9RotationLevel
public import NonLocalLib.Application.C9RotationEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation by Fubini at a moving threshold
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

open C10.Average

local notation "dt" => (volume.restrict (Ioi (0:ℝ)))
variable {m : ℝ}


variable {T : Field n →L[ℝ] Field n}

theorem between (ha : 0 < a) (hl : a < r) (hm : r < m)
    (hs : Strong T a b) (hg : Strong T m c) :
    Strong T r (r * ((2:ℝ)^a * b / |r-a| + (2:ℝ)^m * c / |r-m|)) := by
  intro U hu
  have hr := ha.trans hl
  have hp := hr.trans hm
  obtain ⟨i,j⟩ := massAt_int hr ha.le hl.ne hu
  obtain ⟨i',j'⟩ := massAt_int hr hp.le hm.ne' hu
  let w := fun t => (2:ℝ)^a * b * massAt r a U t + (2:ℝ)^m * c * massAt r m U t
  have h1 := i.const_mul ((2:ℝ)^a * b)
  have h2 := i'.const_mul ((2:ℝ)^m * c)
  have hw : Integrable w dt := h1.add h2
  have h : ∀ᵐ t ∂dt, Integrable (profile r 0 (T U) t) ∧ massAt r 0 (T U) t ≤ w t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,
      ((profile_iff hr ha.le hl.ne U).mpr hu).prod_right_ae,
      ((profile_iff hr hp.le hm.ne' U).mpr hu).prod_right_ae] with t ht hx hy
    exact level_bound ht ha hl hm hs hg hx hy
  have hT : InP r (T U) := by
    apply (profile_iff hr le_rfl hr.ne (T U)).mp
    rw [integrable_prod_iff (profile_meas _ _ _).aestronglyMeasurable]
    refine ⟨h.mono (fun t h => h.1),?_⟩
    apply hw.mono' ((profile_meas r 0 (T U)).stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    filter_upwards [h,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht ht'
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine le_trans (le_of_eq ?_) ht.2
    apply integral_congr_ae
    filter_upwards with x
    exact Real.norm_of_nonneg (layer_pos r 0 (norm_nonneg (T U x)) (le_of_lt ht'))
  obtain ⟨it,jt⟩ := massAt_int hr le_rfl hr.ne hT
  have hc := integral_mono_ae it hw (h.mono (fun t h => h.2))
  unfold w at hc
  rw [jt,sub_zero,abs_of_pos hr,integral_add h1 h2,integral_const_mul,integral_const_mul,j,j'] at hc
  refine ⟨hT,((div_le_iff₀ hr).mp hc).trans_eq ?_⟩
  ring

theorem hilbert_high (n : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Space n, d ≠ 0 → Strong (hilbert d) r C := by
  obtain ⟨B,hB,h⟩ := even_strong n (m:=2) le_rfl (by decide)
  norm_num at h
  rcases hr.eq_or_lt with he|he
  · subst r
    exact ⟨B,hB,h⟩
  obtain ⟨k,hk⟩ := exists_nat_gt r
  have he' : r < (↑(2*k):ℝ) := by push_cast; linarith
  obtain ⟨C,hC,h'⟩ := even_strong n (m:=2*k)
    (by exact_mod_cast (show (2:ℝ) ≤ (↑(2*k):ℝ) by linarith)) (even_two_mul k)
  refine ⟨_,?_,fun d hd => between (by norm_num) he he' (h d hd) (h' d hd)⟩
  have hx := abs_pos.mpr (sub_ne_zero.mpr he.ne')
  have hy := abs_pos.mpr (sub_ne_zero.mpr he'.ne)
  have : 0 < r := by linarith
  positivity

#print axioms hilbert_high

end NonLocalLib.Application.C9.Rotation
