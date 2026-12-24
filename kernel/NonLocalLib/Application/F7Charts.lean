module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F7 · Lipschitz graph geometry

A vertical coordinate h measured from a graph satisfies h(x+t v)=h(x)+t.
In coordinates x=(w,a) this is precisely h(w,a)=a−g(w), with g Lipschitz.
The reflection and its volume distortion are derived from these data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F7Charts
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {c : E}

/-- Local epigraph of a Lipschitz graph through c, using the vertical
coordinate minus the graph height. The graph is defined on the whole
horizontal space, and only the indicated ball is used as a chart. -/
structure Chart (Ω : Set E) (c : E) where
  v : E
  h : E → ℝ
  L : ℝ≥0
  lip : LipschitzWith L h
  shift : ∀ x : E, ∀ t : ℝ, h (x + t • v) = h x + t
  base : h c = 0
  R : ℝ
  pos : 0 < R
  local_graph : ∀ x ∈ ball c R, x ∈ Ω ↔ 0 < h x

def LipschitzBoundary (Ω : Set E) :=
  IsOpen Ω ∧ IsCompact (frontier Ω) ∧ ∀ c ∈ frontier Ω, Nonempty (Chart Ω c)

namespace Chart

variable (d : Chart Ω c)

def reflection (x : E) := x + (-2 * d.h x) • d.v

def fold (x : E) := x + (-2 * min (d.h x) 0) • d.v

def factor := 1 + (‖(-2:ℝ)‖₊ * d.L) * ‖d.v‖₊

private theorem lip_shift (f : E → ℝ) (hf : LipschitzWith d.L f) :
    LipschitzWith d.factor (fun x => x + (-2 * f x) • d.v) := by
  apply LipschitzWith.id.add
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← mul_sub, norm_mul]
  simp only [NNReal.coe_mul, coe_nnNorm]
  have h := hf.dist_le_mul x y
  rw [dist_eq_norm] at h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

theorem lip_fold : LipschitzWith d.factor d.fold := d.lip_shift _ (d.lip.min_const 0)
theorem lip_reflection : LipschitzWith d.factor d.reflection := d.lip_shift _ d.lip

theorem involution (x : E) : d.reflection (d.reflection x) = x := by
  simp only [reflection, d.shift, add_assoc, ← add_smul]
  rw [show -2*d.h x + -2*(d.h x + -2*d.h x) = 0 by ring, zero_smul, add_zero]

theorem fixed {x : E} (hx : 0 ≤ d.h x) : d.fold x = x := by
  simp [fold, min_eq_right hx]

theorem positive {x : E} (hx : d.h x ≠ 0) : 0 < d.h (d.fold x) := by
  rw [fold, d.shift, min_def]
  split <;> rcases hx.lt_or_gt with h|h <;> linarith

theorem region : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball c (2*r),
    x ∈ ball c d.R ∧ d.fold x ∈ ball c d.R := by
  have hc : d.fold c = c := d.fixed d.base.ge
  have h : d.fold ⁻¹' ball c d.R ∈ 𝓝 c :=
    (isOpen_ball.preimage d.lip_fold.continuous).mem_nhds (by
      rw [mem_preimage, hc]
      exact mem_ball_self d.pos)
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds c d.pos) h)
  refine ⟨ε/2, half_pos he, ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact fun _ hx => hε hx

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

private theorem distortion {K : ℝ≥0} {f : E → E} (hf : LipschitzWith K f) (S : Set E) :
    μ (f '' S) ≤ (K:ℝ≥0∞) ^ Module.finrank ℝ E * μ S := by
  let _ := FiniteDimensional.proper ℝ E
  let ν : Measure E := Measure.hausdorffMeasure (Module.finrank ℝ E)
  have h : ν (f '' S) ≤ (K:ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * ν S :=
    hf.hausdorffMeasure_image_le (by positivity) S
  rw [ENNReal.rpow_natCast] at h
  rw [Measure.isAddLeftInvariant_eq_smul μ ν, smul_apply, smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_right h _

theorem domination :
    μ.map d.fold ≤ (1 + (d.factor:ℝ≥0∞) ^ Module.finrank ℝ E) • μ := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply d.lip_fold.continuous.measurable hS, smul_apply,
    smul_eq_mul, add_mul, one_mul]
  have h : d.fold ⁻¹' S ⊆ S ∪ d.reflection '' S := by
    intro x hx
    change d.fold x ∈ S at hx
    rcases le_total 0 (d.h x) with ha|ha
    · exact Or.inl (by rwa [d.fixed ha] at hx)
    exact Or.inr ⟨d.reflection x, by simpa only [fold, min_eq_left ha, reflection] using hx,
      d.involution x⟩
  exact (measure_mono h).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (distortion μ d.lip_reflection _)))

/-- Average unit vertical translates of a strip. Each line meets its
translated strip for a time interval of length at most δ. -/
theorem strip (δ : ℝ) :
    μ (ball c d.R ∩ d.h ⁻¹' Icc 0 δ) ≤
      ENNReal.ofReal δ * μ (ball c (d.R + ‖d.v‖)) := by
  classical
  let S := ball c d.R ∩ d.h ⁻¹' Icc 0 δ
  let U := ball c (d.R + ‖d.v‖)
  have hm : MeasurableSet S :=
    measurableSet_ball.inter (measurableSet_Icc.preimage d.lip.continuous.measurable)
  let F := fun t : ℝ => fun x : E => S.indicator (fun _ => (1:ℝ≥0∞)) (x + t • d.v)
  have hf : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hm).comp
      (measurable_snd.add (measurable_fst.smul measurable_const))
  have he (t : ℝ) : (∫⁻ x, F t x ∂μ) = μ S := by
    rw [show (∫⁻ x, F t x ∂μ) = ∫⁻ x, S.indicator (fun _ => (1:ℝ≥0∞)) x ∂μ from
      lintegral_add_right_eq_self (μ := μ) (S.indicator (fun _ => (1:ℝ≥0∞))) (t • d.v), lintegral_indicator_const hm, one_mul]
  have he' : (∫⁻ t in Icc (0:ℝ) 1, ∫⁻ x, F t x ∂μ) = μ S := by
    simp_rw [he]
    rw [setLIntegral_const, Real.volume_Icc]
    simp
  rw [← he', lintegral_lintegral_swap hf.aemeasurable,
    ← lintegral_indicator_const (show MeasurableSet U from measurableSet_ball)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    let I := Icc (-d.h x) (δ - d.h x)
    have hI : MeasurableSet I := measurableSet_Icc
    have hi : ∀ t, F t x ≤ I.indicator (fun _ => (1:ℝ≥0∞)) t := by
      intro t
      by_cases ht : x + t • d.v ∈ S
      · have h := ht.2
        rw [mem_preimage, d.shift, mem_Icc] at h
        have h' : t ∈ I := ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [F, ht, h']
      simp [F, ht]
    refine ((lintegral_mono hi).trans (setLIntegral_le_lintegral _ _)).trans ?_
    rw [lintegral_indicator_const hI, one_mul, Real.volume_Icc, sub_neg_eq_add, sub_add_cancel]
  rw [indicator_of_notMem hx]
  refine nonpos_iff_eq_zero.mpr ((lintegral_congr_ae
    (g := fun _ => (0:ℝ≥0∞)) ?_).trans lintegral_zero_fun)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply indicator_of_notMem
  intro h
  have hd := mem_ball.mp h.1
  have hn : dist x (x + t • d.v) ≤ ‖d.v‖ := by
    rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact hx (mem_ball.mpr (by linarith only [hd, hn, dist_triangle x (x + t • d.v) c]))

theorem graph_null : μ (ball c d.R ∩ d.h ⁻¹' {0}) = 0 := by
  have h := d.strip μ 0
  simpa using h

end Chart

theorem finite_cover (h : LipschitzBoundary Ω) :
    ∃ (d : ∀ i : frontier Ω, Chart Ω i.val) (r : frontier Ω → ℝ) (t : Finset (frontier Ω)),
      (∀ i, 0 < r i) ∧
      (∀ i, ∀ x ∈ ball i.val (2*r i),
        x ∈ ball i.val (d i).R ∧ (d i).fold x ∈ ball i.val (d i).R) ∧
      ∀ y ∈ frontier Ω, ∃ i ∈ t, y ∈ ball i.val (r i / 2) := by
  classical
  let d : ∀ i : frontier Ω, Chart Ω i.val := fun i => (h.2.2 i i.property).some
  choose r hr hd using fun i => (d i).region
  have hu : frontier Ω ⊆ ⋃ i : frontier Ω, ball i.val (r i / 2) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, mem_ball_self (half_pos (hr _))⟩
  obtain ⟨t, ht⟩ := h.2.1.elim_finite_subcover
    (fun i : frontier Ω => ball i.val (r i / 2)) (fun _ => isOpen_ball) hu
  refine ⟨d, r, t, hr, hd, fun y hy => ?_⟩
  obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.mp (ht hy)
  exact ⟨i, hi, hmem⟩

theorem crossing [FiniteDimensional ℝ E] {x y : E} (hx : x ∈ Ω) (hy : y ∉ Ω) :
    ∃ z ∈ frontier Ω, dist x z ≤ dist x y := by
  obtain ⟨z,hz,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
    (show Ω ≠ univ from (nonempty_compl.mp ⟨y,hy⟩))
  exact ⟨z,hz,he.symm.trans_le (infDist_le_dist_of_mem hy)⟩

end NonLocalLib.Application.F7Charts
