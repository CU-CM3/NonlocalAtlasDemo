module

public import NonLocalLib.Application.H6
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

/-!
# H6 · an extended one-sided Laplace derivative

Use the increasing, right-continuous, unbounded path version of the
clock from Section 1. Only its one-time Laplace transforms enter below.
The finite or infinite mean is recovered from the inverse clock law.
-/

namespace NonLocalLib.Application.H6Slope
open NonLocalLib.Kernel.InverseClock MeasureTheory Set Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ → ℝ}
    {φ : ℝ → ℝ} {a b r : ℝ}

structure Clock (P : Measure Ω) (U : Ω → ℝ → ℝ) (φ : ℝ → ℝ) : Prop where
  paths : ∀ ω, Path (U ω)
  meas : ∀ t ≥ 0, Measurable (fun ω => U ω t)
  zero : φ 0 = 0
  laplace : ∀ a > 0, ∀ r ≥ 0,
    (∫ ω, Real.exp (-a * U ω r) ∂P) = Real.exp (-φ a * r)

def derivative (φ : ℝ → ℝ) : ℝ≥0∞ := ⨆ a : ℝ, ⨆ _ : 0 < a, ENNReal.ofReal (φ a / a)

def scale (n : ℕ) := 1 / ((n:ℝ)+1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_anti : Antitone scale := by
  intro n m h
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem scale_zero : Tendsto scale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall scale_pos⟩

namespace Clock

variable (h : Clock P U φ)
include h

theorem nonneg (ω : Ω) (hr : 0 ≤ r) : 0 ≤ U ω r :=
  (h.paths ω).start.symm.trans_le
    ((h.paths ω).rising.monotoneOn le_rfl hr hr)

theorem read_meas : Measurable (read U) := by
  apply measurable_of_Iic
  intro r
  by_cases hr : 0 ≤ r
  · have he : read U ⁻¹' Iic r = {p : Ω × ℝ | p.2 ≤ U p.1 r} := by
      ext p
      exact (h.paths p.1).inverse_le_iff hr
    rw [he]
    exact measurableSet_le measurable_snd ((h.meas r hr).comp measurable_fst)
  have he : read U ⁻¹' Iic r = ∅ := Set.eq_empty_of_forall_notMem fun p hp =>
    hr (((h.paths p.1).inverse_nonneg p.2).trans hp)
  rw [he]
  exact MeasurableSet.empty

variable [IsProbabilityMeasure P]

theorem int (ha : 0 < a) (hr : 0 ≤ r) :
    Integrable (fun ω => Real.exp (-a * U ω r)) P := by
  refine (integrable_const (1:ℝ)).mono'
    ((measurable_const.mul (h.meas r hr)).exp.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (h.nonneg _ hr)

omit [IsProbabilityMeasure P] in
theorem at_one (ha : 0 < a) :
    (∫ ω, Real.exp (-a * U ω 1) ∂P) = Real.exp (-φ a) := by
  simpa only [mul_one] using h.laplace a ha 1 zero_le_one

theorem pos (ha : 0 < a) : 0 < φ a := by
  have hi := (integrable_const (1:ℝ)).sub (h.int ha zero_le_one)
  have hd (ω : Ω) : 0 < 1 - Real.exp (-a * U ω 1) := by
    have ht : 0 < U ω 1 := (h.paths ω).start.symm.trans_lt
      ((h.paths ω).rising le_rfl zero_le_one zero_lt_one)
    rw [sub_pos,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) ht
  have hp : 0 < ∫ ω, 1 - Real.exp (-a * U ω 1) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => (hd ω).le) hi]
    have eq : Function.support (fun ω => 1 - Real.exp (-a * U ω 1)) = univ :=
      Set.eq_univ_of_forall fun ω => (hd ω).ne'
    rw [eq,measure_univ]
    exact zero_lt_one
  have he : (∫ ω, 1 - Real.exp (-a * U ω 1) ∂P) = 1 - Real.exp (-φ a) := by
    rw [integral_sub (integrable_const _) (h.int ha zero_le_one),h.at_one ha]
    simp
  rw [he,sub_pos,Real.exp_lt_one_iff] at hp
  exact neg_neg_iff_pos.mp hp

theorem exponent_mono (ha : 0 < a) (hab : a ≤ b) : φ a ≤ φ b := by
  have hb := ha.trans_le hab
  rw [← neg_le_neg_iff,← Real.exp_le_exp, ← h.at_one hb, ← h.at_one ha]
  refine integral_mono (h.int hb zero_le_one) (h.int ha zero_le_one) fun ω => ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) (h.nonneg _ zero_le_one))

theorem slope (ha : 0 < a) (hab : a ≤ b) : φ b / b ≤ φ a / a := by
  have hb := ha.trans_le hab
  have hp := div_nonneg ha.le hb.le
  let F (ω : Ω) := Real.exp (-b * U ω 1)
  have eq (ω : Ω) : F ω ^ (a/b) = Real.exp (-a * U ω 1) := by
    unfold F
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hm : Integrable ((fun x : ℝ => x^(a/b)) ∘ F) P := by
    simp only [Function.comp_def,eq]
    exact h.int ha zero_le_one
  have H := (Real.concaveOn_rpow hp ((div_le_one hb).mpr hab)).le_map_integral
    (Real.continuous_rpow_const hp).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω => (Real.exp_pos (-b * U ω 1)).le) (h.int hb zero_le_one) hm
  change (∫ ω, F ω ^ (a/b) ∂P) ≤ (∫ ω, Real.exp (-b * U ω 1) ∂P) ^ (a/b) at H
  simp_rw [eq] at H
  rw [h.at_one ha,h.at_one hb,← Real.exp_mul,Real.exp_le_exp, ← mul_div_assoc,
    le_div_iff₀ hb] at H
  rw [div_le_div_iff₀ hb ha]
  linarith

theorem slope_limit :
    Tendsto (fun a => ENNReal.ofReal (φ a / a)) (𝓝[>] 0) (𝓝 (derivative φ)) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨a,ha⟩ := lt_iSup_iff.mp hz
    obtain ⟨ha,he⟩ := lt_iSup_iff.mp ha
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with b hb hb'
    exact he.trans_le (ENNReal.ofReal_le_ofReal (h.slope hb hb'.le))
  intro z hz
  filter_upwards [eventually_mem_nhdsWithin] with b hb
  exact (le_iSup₂ (f := fun a (_ : 0 < a) => ENNReal.ofReal (φ a / a)) b hb).trans_lt hz

theorem exponent_zero : Tendsto (fun n => φ (scale n)) atTop (𝓝 0) := by
  have H : Tendsto (fun n => ∫ ω, Real.exp (-scale n * U ω 1) ∂P) atTop
      (𝓝 (∫ _ : Ω, (1:ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (h.int (scale_pos n) zero_le_one).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) (Eventually.of_forall fun ω => ?_)
    · filter_upwards with ω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (scale_pos _).le)
        (h.nonneg _ zero_le_one)
    have ht : Tendsto scale atTop (𝓝 0) := scale_zero.mono_right nhdsWithin_le_nhds
    simpa using (ht.neg.mul_const (U ω 1)).rexp
  simp only [fun n => h.at_one (scale_pos n),integral_const,probReal_univ,
    one_smul] at H
  simpa using (H.log one_ne_zero).neg

end Clock

end NonLocalLib.Application.H6Slope

/-!
# H6 · inverse-clock law under exponential discount

The image of e^(-at) dt has density (φ(a)/a)e^(-rφ(a)).
Working with finite measures before removing the discount avoids any
appeal to uniqueness of a non-σ-finite measure from interval values.
-/

namespace NonLocalLib.Application.H6Discount
open NonLocalLib.Kernel.InverseClock MeasureTheory Set Filter Topology NonLocalLib.Application.H6Slope
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ → ℝ}
    {φ : ℝ → ℝ} {a b r : ℝ}

def discount (a t : ℝ) := ENNReal.ofReal (Real.exp (-a*t))

def tilted (φ : ℝ → ℝ) (a t : ℝ) :=
  ENNReal.ofReal (φ a / a) * discount (φ a) t

def source (P : Measure Ω) (a : ℝ) :=
  (P.prod time).withDensity (fun z => discount a z.2)

def target (φ : ℝ → ℝ) (a : ℝ) := time.withDensity (tilted φ a)

theorem md (a : ℝ) : Measurable (discount a) := by unfold discount; fun_prop
theorem tilt_meas (φ : ℝ → ℝ) (a : ℝ) : Measurable (tilted φ a) := measurable_const.mul (md _)

theorem tail (ha : 0 < a) (hr : 0 ≤ r) :
    (∫⁻ t in Ioi r, discount a t ∂time) =
      ENNReal.ofReal (1/a) * discount a r := by
  rw [time,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hr)]
  unfold discount
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) r)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    integral_exp_mul_Ioi (neg_neg_of_pos ha), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem total (ha : 0 < a) : (∫⁻ t, discount a t ∂time) = ENNReal.ofReal (1/a) := by
  have H := tail ha (r := 0) le_rfl
  rw [time,Measure.restrict_restrict measurableSet_Ioi,inter_self] at H
  simpa only [discount,mul_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one] using H

variable [IsProbabilityMeasure P]

theorem md_snd (a : ℝ) : Measurable (fun z : Ω × ℝ => discount a z.2) :=
  (md a).comp measurable_snd

theorem total_source (ha : 0 < a) (P : Measure Ω) [IsProbabilityMeasure P] :
    source P a univ = ENNReal.ofReal (1/a) := by
  rw [source,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (md_snd a).aemeasurable]
  simp [total ha]

theorem total_target (h : Clock P U φ) (ha : 0 < a) :
    target φ a univ = ENNReal.ofReal (1/a) := by
  have hp := h.pos ha
  rw [target,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold tilted
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,total hp,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem target_tail (h : Clock P U φ) (ha : 0 < a) (hr : 0 ≤ r) :
    target φ a (Ioi r) = ENNReal.ofReal (1/a) * discount (φ a) r := by
  have hp := h.pos ha
  rw [target,withDensity_apply _ measurableSet_Ioi]
  unfold tilted
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tail hp hr,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show φ a / a * (1 / φ a) = 1/a by field_simp]

theorem source_tail (h : Clock P U φ) (ha : 0 < a) (hr : 0 ≤ r) :
    (source P a).map (read U) (Ioi r) = ENNReal.ofReal (1/a) * discount (φ a) r := by
  have hm := h.read_meas (measurableSet_Ioi (a := r))
  rw [Measure.map_apply h.read_meas measurableSet_Ioi,source,withDensity_apply _ hm,
    ← lintegral_indicator hm,
    lintegral_prod _ ((md_snd a).indicator hm).aemeasurable]
  have eq (ω : Ω) (t : ℝ) :
      (read U ⁻¹' Ioi r).indicator (fun z => discount a z.2) (ω,t) =
        (Ioi (U ω r)).indicator (discount a) t := by
    have H : r < inverse (U ω) t ↔ U ω r < t := by
      rw [← not_le, (h.paths ω).inverse_le_iff hr,not_le]
    have hiff : (ω,t) ∈ read U ⁻¹' Ioi r ↔ t ∈ Ioi (U ω r) := H
    by_cases ht : t ∈ Ioi (U ω r)
    · rw [indicator_of_mem (hiff.mpr ht),indicator_of_mem ht]
    rw [indicator_of_notMem (mt hiff.mp ht),indicator_of_notMem ht]
  simp_rw [eq,lintegral_indicator measurableSet_Ioi,fun ω => tail ha (h.nonneg ω hr)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold discount
  rw [← ofReal_integral_eq_lintegral_ofReal (h.int ha hr)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le),h.laplace a ha r hr]

private theorem ext_tail {μ ν : Measure ℝ} {A : ℝ≥0∞} (hA : A ≠ ∞)
    (ht : μ univ = A) (hu : ν univ = A) (ht₀ : μ (Ioi 0) = A)
    (hu₀ : ν (Ioi 0) = A) (he : ∀ r : ℝ, 0 ≤ r → μ (Ioi r) = ν (Ioi r)) :
    μ = ν := by
  let _ : IsFiniteMeasure μ := ⟨ht.trans_lt hA.lt_top⟩
  let _ : IsFiniteMeasure ν := ⟨hu.trans_lt hA.lt_top⟩
  apply Measure.ext_of_Iic
  intro r
  have hr : μ (Ioi r) = ν (Ioi r) := by
    rcases le_total 0 r with h|h
    · exact he r h
    have h₁ : μ (Ioi r) = A := le_antisymm ((measure_mono (subset_univ _)).trans_eq ht)
      (ht₀.symm.trans_le (measure_mono (Ioi_subset_Ioi h)))
    have h₂ : ν (Ioi r) = A := le_antisymm ((measure_mono (subset_univ _)).trans_eq hu)
      (hu₀.symm.trans_le (measure_mono (Ioi_subset_Ioi h)))
    exact h₁.trans h₂.symm
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _),
    measure_compl measurableSet_Ioi (measure_ne_top ν _), hr,ht,hu]

theorem image (h : Clock P U φ) (ha : 0 < a) :
    (source P a).map (read U) = target φ a := by
  refine ext_tail ENNReal.ofReal_ne_top ?_ (total_target h ha) ?_ ?_
    (fun r hr => (source_tail h ha hr).trans (target_tail h ha hr).symm)
  · rw [Measure.map_apply h.read_meas MeasurableSet.univ,preimage_univ,total_source ha]
  · simp [source_tail h ha (r := 0) le_rfl, discount]
  simp [target_tail h ha (r := 0) le_rfl, discount]

theorem discounted (h : Clock P U φ) (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, discount a z.2 * f (read U z) ∂P.prod time) =
      ∫⁻ t, tilted φ a t * f t ∂time := by
  change (∫⁻ z, ((fun z : Ω × ℝ => discount a z.2) * (f ∘ read U)) z ∂P.prod time) = _
  rw [← lintegral_withDensity_eq_lintegral_mul _ (md_snd a)
    (hf.comp h.read_meas)]
  change (∫⁻ z, f (read U z) ∂source P a) = _
  rw [← lintegral_map hf h.read_meas,image h ha,target,
    lintegral_withDensity_eq_lintegral_mul _ (tilt_meas _ _) hf]
  rfl

end NonLocalLib.Application.H6Discount

/-!
# H6 · removing the discount, including infinite clock mean
-/

namespace NonLocalLib.Application.H6Average
open NonLocalLib.Kernel.InverseClock MeasureTheory Set Filter Topology
open NonLocalLib.Application.H6Slope NonLocalLib.Application.H6Discount
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {φ : ℝ → ℝ} {a b r : ℝ}

theorem md_anti (hab : a ≤ b) (hr : 0 ≤ r) : discount b r ≤ discount a r :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hr))

theorem md_limit {A : ℕ → ℝ} (h : Tendsto A atTop (𝓝 0)) (r : ℝ) :
    Tendsto (fun n => discount (A n) r) atTop (𝓝 1) := by
  unfold discount
  simpa only [neg_zero, zero_mul,Real.exp_zero,ENNReal.ofReal_one] using
    ENNReal.tendsto_ofReal (h.neg.mul_const r).rexp

theorem derivative_pos (h : Clock P U φ) : 0 < derivative φ := by
  have H := ENNReal.ofReal_pos.mpr (div_pos (h.pos zero_lt_one) zero_lt_one)
  exact H.trans_le (le_iSup₂ (f := fun a (_ : 0 < a) => ENNReal.ofReal (φ a / a)) 1 zero_lt_one)

theorem tilted_limit (h : Clock P U φ) (r : ℝ) :
    Tendsto (fun n => tilted φ (scale n) r) atTop (𝓝 (derivative φ)) := by
  have H := ENNReal.Tendsto.mul (h.slope_limit.comp scale_zero)
    (Or.inl (derivative_pos h).ne') (md_limit h.exponent_zero r) (Or.inl one_ne_zero)
  rw [mul_one] at H
  exact H

theorem tilted_anti (h : Clock P U φ) (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r) :
    tilted φ b r ≤ tilted φ a r :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal (h.slope ha hab))
    (md_anti (h.exponent_mono ha hab) hr)

private theorem limit_const {w : ℕ → ℝ≥0∞} {d : ℝ≥0∞} (hd : 0 < d)
    (hw : Tendsto w atTop (𝓝 d)) (c : ℝ≥0∞) :
    Tendsto (fun n => w n * c) atTop (𝓝 (d * c)) := by
  by_cases hc : c = 0
  · simp [hc]
  exact ENNReal.Tendsto.mul hw (Or.inl hd.ne') tendsto_const_nhds (Or.inl hc)

theorem average (h : Clock P U φ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ t, f (inverse (U ω) t) ∂time ∂P) = derivative φ * ∫⁻ r, f r ∂time := by
  let F (n : ℕ) (z : Ω × ℝ) := discount (scale n) z.2 * f (read U z)
  let G (n : ℕ) (t : ℝ) := tilted φ (scale n) t * f t
  have H : Tendsto (fun n => ∫⁻ z, F n z ∂P.prod time) atTop
      (𝓝 (∫⁻ z, f (read U z) ∂P.prod time)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (((md _).comp measurable_snd).mul (hf.comp h.read_meas)).aemeasurable)
      ?_ (Eventually.of_forall fun z => ?_)
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ))))] with z hz
      exact fun i j hij => mul_le_mul_left (md_anti (scale_anti hij) (le_of_lt hz)) _
    simpa only [one_mul] using limit_const zero_lt_one
      (md_limit (scale_zero.mono_right nhdsWithin_le_nhds) z.2) (f (read U z))
  have K : Tendsto (fun n => ∫⁻ t, G n t ∂time) atTop
      (𝓝 (∫⁻ t, derivative φ * f t ∂time)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => ((tilt_meas _ _).mul hf).aemeasurable) ?_
      (Eventually.of_forall fun t => limit_const (derivative_pos h) (tilted_limit h t) (f t))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun i j hij => mul_le_mul_left
      (tilted_anti h (scale_pos j) (scale_anti hij) (le_of_lt ht)) _
  have T := tendsto_nhds_unique H (K.congr'
    (Eventually.of_forall fun n => (discounted h (scale_pos n) hf).symm))
  have hm : Measurable (fun z => f (read U z)) := hf.comp h.read_meas
  rw [lintegral_prod _ hm.aemeasurable,lintegral_const_mul _ hf] at T
  exact T

theorem mean (h : Clock P U φ) (hr : 0 ≤ r) :
    (∫⁻ ω, ENNReal.ofReal (U ω r) ∂P) = derivative φ * ENNReal.ofReal r := by
  have H := average h (measurable_const (a := (1:ℝ≥0∞)) |>.indicator
    (measurableSet_Iic (a := r)))
  have he (ω : Ω) (t : ℝ) :
      (Iic r).indicator (fun _ => (1:ℝ≥0∞)) (inverse (U ω) t) =
      (Iic (U ω r)).indicator (fun _ => (1:ℝ≥0∞)) t := by
    simp only [indicator, mem_Iic,(h.paths ω).inverse_le_iff hr]
  simp_rw [he,lintegral_indicator_const measurableSet_Iic, one_mul,time_Iic] at H
  exact H

end NonLocalLib.Application.H6Average

/-!
# H6 · exits of arbitrary lifetime

An inverse clock hits every intermediate positive time. This yields
the survival event and avoids identifying the time of exit with a
chosen side of a jump. Single time endpoints do not change the
Lebesgue occupation. Both the clock mean and lifetime can be infinite.
-/

namespace NonLocalLib.Application.H6Occupation
open NonLocalLib.Kernel.InverseClock MeasureTheory Set Filter Topology
open NonLocalLib.Application.H6Slope NonLocalLib.Application.H6Average
open scoped ENNReal

variable {Ω W E : Type*} {D : Set E} {X : ℝ → E} {t : ℝ}

def alive (D : Set E) (X : ℝ → E) := {t : ℝ | ∀ r ∈ Ioc 0 t, X r ∈ D}

def exit (D : Set E) (X : ℝ → E) : ℝ≥0∞ :=
  ⨅ r : ℝ, ⨅ _ : 0 < r ∧ X r ∉ D, ENNReal.ofReal r

def stopped (D : Set E) (X : ℝ → E) (f : E → ℝ≥0∞) :=
  (alive D X).indicator (f ∘ X)

def occupation (D : Set E) (X : ℝ → E) (f : E → ℝ≥0∞) :=
  ∫⁻ t in {t : ℝ | ENNReal.ofReal t < exit D X}, f (X t) ∂time

theorem until_exit (h : ENNReal.ofReal t < exit D X) : t ∈ alive D X := by
  intro r hr
  by_contra he
  have hv : exit D X ≤ ENNReal.ofReal r :=
    iInf₂_le (f := fun r (_ : 0 < r ∧ X r ∉ D) => ENNReal.ofReal r) r ⟨hr.1,he⟩
  exact h.not_ge (hv.trans (ENNReal.ofReal_le_ofReal hr.2))

theorem le_exit (h : t ∈ alive D X) : ENNReal.ofReal t ≤ exit D X := by
  refine le_iInf₂ fun r hr => ENNReal.ofReal_le_ofReal ?_
  exact le_of_not_gt fun ht => hr.2 (h r ⟨hr.1,ht.le⟩)

theorem occupation_eq (D : Set E) (X : ℝ → E) (f : E → ℝ≥0∞) :
    occupation D X f = ∫⁻ t, stopped D X f t ∂time := by
  have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < exit D X} :=
    measurableSet_lt measurable_id.ennreal_ofReal measurable_const
  rw [occupation,← lintegral_indicator hm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,Measure.ae_ne _ (exit D X).toReal] with t ht he
  have hne : ENNReal.ofReal t ≠ exit D X := by
    intro h
    exact he ((ENNReal.toReal_ofReal (le_of_lt ht)).symm.trans (congrArg ENNReal.toReal h))
  have eq : ENNReal.ofReal t < exit D X ↔ t ∈ alive D X :=
    ⟨until_exit,fun h => lt_of_le_of_ne (le_exit h) hne⟩
  by_cases ht : ENNReal.ofReal t < exit D X
  · rw [indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal t < exit D X} from ht),stopped,
      indicator_of_mem (eq.mp ht)]
    rfl
  rw [indicator_of_notMem (show t ∉ {t : ℝ | ENNReal.ofReal t < exit D X} from ht),stopped,
    indicator_of_notMem (mt eq.mpr ht)]

theorem survival {S : ℝ → ℝ} (h : Path S) :
    t ∈ alive D (X ∘ inverse S) ↔ inverse S t ∈ alive D X := by
  constructor
  · intro hX r hr
    rcases hr.2.eq_or_lt with he|he
    · rw [he]
      have ht : 0 < t := by
        by_contra! ht
        have H := (h.inverse_le_iff (r := 0) le_rfl).mpr (ht.trans_eq h.start.symm)
        exact (hr.1.trans_le hr.2).not_ge H
      exact hX t ⟨ht,le_rfl⟩
    have hl : 0 < S r := h.start.symm.trans_lt (h.rising le_rfl hr.1.le hr.1)
    have hu : S r < t := lt_of_not_ge fun ha => he.not_ge
      ((h.inverse_le_iff hr.1.le).mpr ha)
    have H := hX (S r) ⟨hl,hu.le⟩
    simpa only [Function.comp_apply,H6.reaches h hr.1] using H
  intro hX r hr
  exact hX _ ⟨h.inverse_pos hr.1,h.inverse_monotone hr.2⟩

theorem changed {S : ℝ → ℝ} (h : Path S) (D : Set E) (X : ℝ → E) (f : E → ℝ≥0∞) :
    occupation D (X ∘ inverse S) f =
      ∫⁻ t, stopped D X f (inverse S t) ∂time := by
  rw [occupation_eq]
  refine lintegral_congr fun t => ?_
  unfold stopped
  by_cases ht : t ∈ alive D (X ∘ inverse S)
  · rw [indicator_of_mem ht, indicator_of_mem ((survival h).mp ht)]
    rfl
  rw [indicator_of_notMem ht, indicator_of_notMem (mt (survival h).mpr ht)]

variable [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ → ℝ}
    {φ : ℝ → ℝ} {f : E → ℝ≥0∞} {Y : W → ℝ → E}

/-- Theorem 3.1, p. 12. Under the independent product law, occupation
up to the first exit is multiplied by the extended right derivative
of the Laplace exponent. The identity for all nonnegative observables
includes indicators and thus identifies the occupation measures.
The state path and its survival event are jointly measurable. -/
theorem stopped_occupation (h : Clock P U φ) (Q : Measure W) [IsProbabilityMeasure Q]
    (hY : Measurable (Function.uncurry Y))
    (hD : MeasurableSet {p : W × ℝ | p.2 ∈ alive D (Y p.1)})
    (hf : Measurable f) :
    Tendsto (fun a => ENNReal.ofReal (φ a / a)) (𝓝[>] 0) (𝓝 (derivative φ)) ∧
    (∫⁻ ω, ENNReal.ofReal (U ω 1) ∂P) = derivative φ ∧
    (∫⁻ p : W × Ω, occupation D (Y p.1 ∘ inverse (U p.2)) f ∂Q.prod P) =
      derivative φ * ∫⁻ w, occupation D (Y w) f ∂Q := by
  refine ⟨h.slope_limit,by simpa using mean h (r := 1) zero_le_one,?_⟩
  let G (w : W) := stopped D (Y w) f
  have hm : Measurable (Function.uncurry G) := (hf.comp hY).indicator hD
  have hZ : Measurable (fun p : (W × Ω) × ℝ => inverse (U p.1.2) p.2) :=
    h.read_meas.comp (measurable_fst.snd.prodMk measurable_snd)
  have he (p : W × Ω) : occupation D (Y p.1 ∘ inverse (U p.2)) f =
      ∫⁻ t, G p.1 (inverse (U p.2) t) ∂time := changed (h.paths _) _ _ _
  have hs : Measurable (fun p : W × Ω => occupation D (Y p.1 ∘ inverse (U p.2)) f) := by
    simp_rw [he]
    exact (hm.comp (measurable_fst.fst.prodMk hZ)).lintegral_prod_right'
  have hg : Measurable (fun w => occupation D (Y w) f) := by
    simp_rw [occupation_eq]
    exact hm.lintegral_prod_right
  rw [lintegral_prod _ hs.aemeasurable, ← lintegral_const_mul _ hg]
  refine lintegral_congr fun w => ?_
  rw [occupation_eq]
  exact (lintegral_congr fun ω => he (w,ω)).trans <| average h (f := G w) (hm.comp (measurable_const.prodMk measurable_id))


end NonLocalLib.Application.H6Occupation
