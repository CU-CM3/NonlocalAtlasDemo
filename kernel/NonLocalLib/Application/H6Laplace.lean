module

public import NonLocalLib.Application.H6Subordinator
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

/-!
# H6 · Laplace uniqueness for Banach-valued continuous curves

Iterate the polynomial x²(3−2x) on a single exponential. It converges
pointwise to the indicator of a time interval except at the endpoint.
This gives uniqueness from positive real parameters alone.
-/

namespace NonLocalLib.Application.H6Laplace

open MeasureTheory Set Real Filter Topology
open scoped Interval

def shape (x : ℝ) := x^2 * (3-2*x)

def pulse (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => shape (pulse x n)

theorem shrink {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/2) :
    0 ≤ shape x ∧ shape x ≤ x := by
  unfold shape
  refine ⟨mul_nonneg (sq_nonneg _) (by linarith),?_⟩
  nlinarith only [mul_nonneg hx (mul_nonneg (show 0 ≤ 1-x by linarith)
    (show 0 ≤ 1-2*x by linarith))]

theorem reflect (x : ℝ) (n : ℕ) : pulse (1-x) n = 1-pulse x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pulse, pulse, ih, shape, shape]
    ring

theorem shrink_all {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/2) (n : ℕ) :
    0 ≤ pulse x n ∧ pulse x n ≤ x := by
  induction n with
  | zero => exact ⟨hx,le_rfl⟩
  | succ n ih =>
    rw [pulse]
    have h := shrink ih.1 (ih.2.trans ht)
    exact ⟨h.1,h.2.trans ih.2⟩

theorem unit {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) (n : ℕ) :
    0 ≤ pulse x n ∧ pulse x n ≤ 1 := by
  rcases le_total x (1/2) with h|h
  · exact ⟨(shrink_all h₀ h n).1,(shrink_all h₀ h n).2.trans h₁⟩
  have hn := shrink_all (sub_nonneg.mpr h₁) (by linarith) n
  rw [reflect] at hn
  constructor <;> linarith

theorem shrink_limit {x : ℝ} (hx : 0 ≤ x) (ht : x < 1/2) :
    Tendsto (pulse x) atTop (𝓝 0) := by
  have h (n : ℕ) := shrink_all hx ht.le n
  have hm : Antitone (pulse x) := antitone_nat_of_succ_le fun n =>
    (shrink (h n).1 ((h n).2.trans ht.le)).2
  let l := ⨅ n, pulse x n
  have hl : Tendsto (pulse x) atTop (𝓝 l) :=
    tendsto_atTop_ciInf hm ⟨0,forall_mem_range.mpr fun n => (h n).1⟩
  have hn := ge_of_tendsto hl (Eventually.of_forall fun n => (h n).1)
  have hh := (le_of_tendsto hl (Eventually.of_forall fun n => (h n).2)).trans_lt ht
  have hc : Continuous shape := by unfold shape; fun_prop
  have he : shape l = l := tendsto_nhds_unique ((hc.tendsto _).comp hl)
    (show Tendsto (shape ∘ pulse x) atTop (𝓝 l) from
      (tendsto_add_atTop_iff_nat 1).mpr hl)
  have eq : l * ((1-l)*(1-2*l)) = 0 := by unfold shape at he; linarith
  have hz := (mul_eq_zero.mp eq).resolve_right
    (mul_pos (by linarith : 0 < 1-l) (by linarith : 0 < 1-2*l)).ne'
  rwa [hz] at hl

theorem grow_limit {x : ℝ} (hx : 1/2 < x) (ht : x ≤ 1) :
    Tendsto (pulse x) atTop (𝓝 1) := by
  have h := (shrink_limit (sub_nonneg.mpr ht) (by linarith)).const_sub 1
  simpa only [reflect,sub_sub_cancel,sub_zero] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : ℝ → E} {a b r : ℝ}

def weighted (a : ℝ) (u : ℝ → E) (t : ℝ) := exp (-a*t) • u t

def lap (a : ℝ) (u : ℝ → E) := ∫ t in Ioi (0:ℝ), weighted a u t

def Good (u : ℝ → E) := ∀ a > 0, IntegrableOn (weighted a u) (Ioi 0)

structure Curve (u : ℝ → E) : Prop where
  cont : Continuous u
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖u t‖ ≤ M

omit [CompleteSpace E] in
theorem Curve.good (h : Curve u) : Good u := by
  intro a ha
  obtain ⟨M,hM,hb⟩ := h.bounded
  have hm : Continuous (weighted a u) := by
    have h := h.cont
    unfold weighted
    fun_prop
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const M).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [weighted,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hb t) (exp_pos _).le

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem Curve.sub (hu : Curve u) (hv : Curve v) : Curve (fun t => u t - v t) := by
  obtain ⟨M,hM,h⟩ := hu.bounded
  obtain ⟨N,hN,h'⟩ := hv.bounded
  exact ⟨hu.cont.sub hv.cont, M+N,add_nonneg hM hN,
    fun t => (norm_sub_le _ _).trans (add_le_add (h t) (h' t))⟩

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem curve_const (x : E) : Curve (fun _ => x) :=
  ⟨continuous_const,‖x‖,norm_nonneg _,fun _ => le_rfl⟩

omit [CompleteSpace E] in
theorem Good.sub (hu : Good u) (hv : Good v) : Good (fun t => u t-v t) := by
  intro a ha
  unfold weighted
  simp only [smul_sub]
  exact (hu a ha).sub (hv a ha)

omit [CompleteSpace E] in
theorem lap_sub (ha : 0 < a) (hu : Good u) (hv : Good v) :
    lap a (fun t => u t-v t) = lap a u - lap a v := by
  unfold lap
  simp only [weighted,smul_sub]
  exact integral_sub (hu a ha) (hv a ha)

def Vanish (u : ℝ → E) := Good u ∧ ∀ a > 0, lap a u = 0

omit [CompleteSpace E] in
theorem Vanish.sub (hu : Vanish u) (hv : Vanish v) : Vanish (fun t => u t-v t) :=
  ⟨hu.1.sub hv.1,fun a ha => by rw [lap_sub ha hu.1 hv.1,hu.2 _ ha,hv.2 _ ha,sub_zero]⟩

omit [CompleteSpace E] in
theorem Vanish.smul (hu : Vanish u) (c : ℝ) : Vanish (fun t => c • u t) := by
  have eq (a : ℝ) : weighted a (fun t => c • u t) = fun t => c • weighted a u t := by
    ext t
    exact smul_comm _ _ _
  constructor
  · intro a ha
    rw [eq]
    exact (hu.1 _ ha).smul c
  intro a ha
  rw [lap,eq,integral_smul,← lap,hu.2 a ha,smul_zero]

omit [CompleteSpace E] in
theorem Vanish.shift (hu : Vanish u) (ha : 0 < a) : Vanish (weighted a u) := by
  have eq (b : ℝ) : weighted b (weighted a u) = weighted (b+a) u := by
    ext t
    rw [weighted,weighted,weighted,smul_smul,← exp_add,neg_add,add_mul]
  constructor
  · intro b hb
    rw [eq]
    exact hu.1 _ (add_pos hb ha)
  intro b hb
  rw [lap,eq,← lap]
  exact hu.2 _ (add_pos hb ha)

omit [CompleteSpace E] in
theorem Vanish.pulses (ha : 0 < a) (n : ℕ) (hu : Vanish u) :
    Vanish (fun t => pulse (exp (-a*t)) n • u t) := by
  induction n generalizing u with
  | zero => exact hu.shift ha
  | succ n ih =>
    have h := ih (ih hu)
    have H := (h.smul 3).sub ((ih h).smul 2)
    have eq : (fun t => pulse (exp (-a*t)) (n+1) • u t) =
        (fun t => (3:ℝ) • pulse (exp (-a*t)) n • pulse (exp (-a*t)) n • u t -
          (2:ℝ) • pulse (exp (-a*t)) n • pulse (exp (-a*t)) n • pulse (exp (-a*t)) n • u t) := by
      ext t
      rw [pulse,shape]
      module
    rw [eq]
    exact H

omit [CompleteSpace E] in
theorem Vanish.initial (hu : Vanish u) (hr : 0 < r) :
    (∫ t in (0:ℝ)..r, weighted 1 u t) = 0 := by
  let a := Real.log 2 / r
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) hr
  have he : exp (-a*r) = 1/2 := by
    rw [neg_mul,exp_neg,show a*r = Real.log 2 from div_mul_cancel₀ _ hr.ne',
      exp_log (by norm_num),one_div]
  let F (n : ℕ) (t : ℝ) := pulse (exp (-a*t)) n • weighted 1 u t
  have H (n : ℕ) : IntegrableOn (F n) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), F n t) = 0 := by
    have eq : F n = weighted 1 (fun t => pulse (exp (-a*t)) n • u t) := by
      ext t
      exact smul_comm _ _ _
    rw [eq]
    exact ⟨(hu.pulses ha n).1 _ zero_lt_one,(hu.pulses ha n).2 _ zero_lt_one⟩
  have ht : Tendsto (fun n => ∫ t in Ioi (0:ℝ), F n t) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), (Iio r).indicator (weighted 1 u) t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖weighted 1 u t‖)
      (fun n => (H n).1.aestronglyMeasurable) (hu.1 _ zero_lt_one).norm ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
      have h' := unit (exp_pos _).le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (le_of_lt h))) n
      unfold F
      rw [norm_smul,Real.norm_of_nonneg h'.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h'.2
    filter_upwards [ae_restrict_mem measurableSet_Ioi,Measure.ae_ne _ r] with t h hn
    have hn₀ := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (le_of_lt h))
    rcases hn.lt_or_gt with h'|h'
    · have hl := grow_limit (he.symm.trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_neg_left h' (neg_neg_of_pos ha)))) hn₀
      rw [indicator_of_mem (show t ∈ Iio r from h')]
      simpa only [one_smul] using hl.smul (tendsto_const_nhds (x := weighted 1 u t))
    have hl := shrink_limit (exp_pos _).le
      ((exp_lt_exp.mpr (mul_lt_mul_of_neg_left h' (neg_neg_of_pos ha))).trans_eq he)
    rw [indicator_of_notMem (show t ∉ Iio r from h'.not_gt)]
    simpa only [zero_smul] using hl.smul (tendsto_const_nhds (x := weighted 1 u t))
  have hx := tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (H n).2.symm))
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi,← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le] at hx
  exact hx

theorem unique (hu : Good u) (hv : Good v) (hc : Continuous u) (hd : Continuous v)
    (h : ∀ a > 0, lap a u = lap a v) {t : ℝ} (ht : 0 < t) : u t = v t := by
  have H : Vanish (fun t => u t-v t) :=
    ⟨hu.sub hv,fun a ha => by rw [lap_sub ha hu hv,h a ha,sub_self]⟩
  have hm : Continuous (weighted 1 (fun t => u t-v t)) := by unfold weighted; fun_prop
  have h' := intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable 0 t)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt
  have eq : (fun y => ∫ x in (0:ℝ)..y, weighted 1 (fun t => u t-v t) x) =ᶠ[𝓝 t]
      fun _ => 0 := (lt_mem_nhds ht).mono fun _ hy => H.initial hy
  have hz := h'.unique ((hasDerivAt_const t (0:E)).congr_of_eventuallyEq eq)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (exp_pos _).ne')

#print axioms unique

end NonLocalLib.Application.H6Laplace
