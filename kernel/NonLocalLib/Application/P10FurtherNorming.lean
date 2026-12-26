module

public import NonLocalLib.Application.P10FurtherProduct
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A norming test and uniform boundedness at time zero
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
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]


def normingPower (r a : ℝ) := if 0 ≤ a then ‖a‖ ^ (r - 1) else -(‖a‖ ^ (r - 1))

theorem normingPower_norm (r a : ℝ) : ‖normingPower r a‖ = ‖a‖ ^ (r-1) := by
  have h := Real.rpow_nonneg (norm_nonneg a) (r-1)
  unfold normingPower
  split <;> simp only [norm_neg,Real.norm_of_nonneg h]

theorem normingPower_mul (r a : ℝ) (hr : 1 < r) :
    a * normingPower r a = ‖a‖^r := by
  by_cases h : a = 0
  · simp [h,Real.zero_rpow (show r ≠ 0 by linarith)]
  rw [show ‖a‖ ^ r = ‖a‖ * ‖a‖ ^ (r-1) by
    rw [Real.rpow_sub_one (norm_ne_zero_iff.mpr h)]
    field_simp]
  unfold normingPower
  split
  · rw [Real.norm_of_nonneg (by assumption : 0 ≤ a)]
  · rw [Real.norm_of_nonpos (by linarith : a ≤ 0)]
    ring

theorem norming_test (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hr : 1 < p.toReal) (hd : (p.toReal - 1) * q.toReal = p.toReal)
    (u : Lp ℝ p μ) :
    ∃ g : Lp ℝ q μ, pair μ p q u g = ‖u‖ ^ p.toReal ∧ ‖g‖ = ‖u‖ ^ (p.toReal - 1) := by
  let f := fun x => normingPower p.toReal (u x)
  have hm : AEStronglyMeasurable f μ := by
    unfold f normingPower
    have hm := (Lp.stronglyMeasurable u).measurable
    exact (Measurable.ite (measurableSet_le measurable_const hm)
      (hm.norm.pow_const _) (hm.norm.pow_const _).neg).aestronglyMeasurable
  have hx (x) : ‖f x‖ ^ q.toReal = ‖u x‖ ^ p.toReal := by
    rw [show ‖f x‖ = _ from normingPower_norm p.toReal (u x),←Real.rpow_mul (norm_nonneg _),hd]
  have hi : MemLp f q μ := by
    apply (integrable_norm_rpow_iff hm (index_pos q).ne' hq).mp
    simp_rw [hx]
    exact (Lp.memLp u).integrable_norm_rpow (index_pos p).ne' hp
  let g := hi.toLp f
  have hg : ⇑g =ᵐ[μ] f := hi.coeFn_toLp
  refine ⟨g,?_,?_⟩
  · rw [pair_eq,norm_power hp]
    apply integral_congr_ae
    filter_upwards [hg] with x h
    rw [h]
    exact normingPower_mul _ _ hr
  · apply Real.rpow_left_inj (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      (ENNReal.toReal_pos (index_pos q).ne' hq).ne' |>.mp
    rw [norm_power hq,← Real.rpow_mul (norm_nonneg _) ,hd,norm_power hp]
    apply integral_congr_ae
    filter_upwards [hg] with x h
    rw [h,hx]

theorem dual_control (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hr : 1 < p.toReal) (hd : (p.toReal - 1) * q.toReal = p.toReal)
    (u : Lp ℝ p μ) : ‖u‖ ≤ ‖pair μ p q u‖ := by
  by_cases h : u = 0
  · simp [h]
  obtain ⟨g,hg,hn⟩ := norming_test hp hq hr hd u
  have ht := (pair μ p q u).le_opNorm g
  rw [hg,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),hn] at ht
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) (p.toReal-1))
  rw [show ‖u‖ * ‖u‖ ^ (p.toReal - 1) = ‖u‖ ^ p.toReal by
    rw [Real.rpow_sub_one (norm_ne_zero_iff.mpr h)]
    field_simp]
  exact ht

theorem uniform_initial (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hr : 1 < p.toReal) (hd : (p.toReal - 1) * q.toReal = p.toReal)
    {a : ℕ → Lp ℝ p μ} (h : ∀ v : Lp ℝ q μ, ∃ r, Tendsto
      (fun n => pair μ p q (a n) v) atTop (𝓝 r)) :
    ∃ L : ℝ, ∀ n, ‖a n‖ ≤ L := by
  have hu : ∀ v : Lp ℝ q μ, ∃ L : ℝ, ∀ n, ‖pair μ p q (a n) v‖ ≤ L := by
    intro v
    obtain ⟨r,ht⟩ := h v
    obtain ⟨L,hL⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
    exact ⟨L,fun n => hL _ (mem_range_self n)⟩
  obtain ⟨L,hL⟩ := banach_steinhaus (g := fun n => pair μ p q (a n)) hu
  exact ⟨L,fun n => (dual_control hp hq hr hd _).trans (hL n)⟩

end NonLocalLib.Application.P10.Periodic
