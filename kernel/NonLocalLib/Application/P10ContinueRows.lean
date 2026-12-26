module

public import NonLocalLib.Application.P10ContinueAverage
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform operator bounds from row and column integrals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {q C : ℝ}

theorem row_bound {w f : S → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hi : Integrable w μ) (hb : ∫ x, w x ∂μ ≤ C)
    (hf : ∀ x, 0 ≤ f x) (hj : Integrable (fun x => w x * f x) μ)
    (hk : Integrable (fun x => w x * f x ^ q) μ) (hq : 1 ≤ q) :
    (∫ x, w x * f x ∂μ)^q ≤ C^(q-1) * ∫ x, w x * f x ^ q ∂μ := by
  let g := fun x => ENNReal.ofReal (w x)
  let m := μ.withDensity g
  have hm : Measurable g := hw.ennreal_ofReal
  have ht : ∀ᵐ x ∂μ, g x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (x) : (g x).toReal = w x := ENNReal.toReal_ofReal (hn x)
  have hd : (∫⁻ x, g x ∂μ) = ENNReal.ofReal (∫ x, w x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)).symm
  have := isFiniteMeasure_withDensity (μ := μ) (f := g)
    (ne_of_eq_of_ne hd ENNReal.ofReal_ne_top)
  have hmass : m.real univ ≤ C := by
    unfold Measure.real m
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hd,
      ENNReal.toReal_ofReal (integral_nonneg hn)]
    exact hb
  have eq (u : S → ℝ) : (∫ x, w x * u x ∂μ) = ∫ x, u x ∂m := by
    unfold m
    rw [integral_withDensity_eq_integral_toReal_smul hm ht]
    simp only [smul_eq_mul,he]
  rw [eq f,eq (fun x => f x ^ q)]
  have hq' := zero_lt_one.trans_le hq
  by_cases h0 : m = 0
  · rw [h0]
    simp [Real.zero_rpow hq'.ne']
  have : NeZero m := ⟨h0⟩
  have ij : Integrable f m := by
    apply (integrable_withDensity_iff_integrable_smul' hm ht).mpr
    simpa only [smul_eq_mul,he] using hj
  have ik : Integrable (fun x => f x ^ q) m := by
    apply (integrable_withDensity_iff_integrable_smul' hm ht).mpr
    simpa only [smul_eq_mul,he] using hk
  have hp : 0 < m.real univ := ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr h0) (measure_ne_top _ _)
  have h := (convexOn_rpow hq).map_average_le
    (continuousOn_id.rpow_const (fun _ _ => Or.inr hq'.le)) isClosed_Ici
    (Eventually.of_forall hf) ij ik
  rw [average_eq,average_eq,smul_eq_mul,smul_eq_mul,
    Real.mul_rpow (by positivity) (integral_nonneg hf),Real.inv_rpow hp.le] at h
  apply LE.le.trans _ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hp.le hmass (sub_nonneg.mpr hq))
    (integral_nonneg fun x => Real.rpow_nonneg (hf x) _))
  rw [Real.rpow_sub_one hp.ne']
  have hpow := Real.rpow_pos_of_pos hp q
  field_simp at h ⊢
  exact h

structure Bound (μ : Measure S) (k : S → S → ℝ) (C : ℝ) : Prop where
  measurable : Measurable (Function.uncurry k)
  positive : 0 < C
  row : ∀ x, Integrable (fun y => |k x y|) μ ∧ (∫ y, |k x y| ∂μ) ≤ C
  column : ∀ y, Integrable (fun x => |k x y|) μ ∧ (∫ x, |k x y| ∂μ) ≤ C

def kernel (μ : Measure S) (k : S → S → ℝ) (u : S → ℝ) (x : S) :=
  ∫ y, k x y * u y ∂μ

def envelope (μ : Measure S) (k : S → S → ℝ) (u : S → ℝ) (x : S) :=
  ∫ y, |k x y| * u y ∂μ

variable {k : S → S → ℝ} {f : S → ℝ} [IsFiniteMeasure μ]

theorem Bound.major (h : Bound μ k C) (hf : StronglyMeasurable f)
    (hi : Integrable f μ) (hn : ∀ y, 0 ≤ f y) :
    Integrable (fun z : S × S => |k z.1 z.2| * f z.2) (μ.prod μ) ∧
    (∫ x, envelope μ k f x ∂μ) ≤ C * ∫ y, f y ∂μ := by
  let F := fun y x => |k x y| * f y
  have hF : StronglyMeasurable (Function.uncurry F) :=
    (h.measurable.comp measurable_swap).stronglyMeasurable.norm.mul
      (hf.comp_measurable measurable_fst)
  have he (y x) : 0 ≤ F y x := mul_nonneg (abs_nonneg _) (hn _)
  have hh (y) : Integrable (F y) μ := (h.column y).1.mul_const _
  have hu (y) : (∫ x, F y x ∂μ) ≤ C * f y := by
    unfold F
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h.column y).2 (hn y)
  have hJ : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hh, (hi.const_mul C).mono' hF.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards with y
    change ‖∫ x, ‖F y x‖ ∂μ‖ ≤ C * f y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (he y _)]
    exact hu y
  refine ⟨hJ.swap,?_⟩
  unfold envelope
  rw [←integral_integral_swap hJ,←integral_const_mul]
  exact integral_mono hJ.integral_prod_left (hi.const_mul C) hu

end NonLocalLib.Application.P10.Periodic
