module

public import NonLocalLib.Application.N2Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

omit [Nontrivial E] in
section

def flag (Ω : Set E) := Ω.indicator (fun _ => (1:ℝ))

/-- A nonempty bounded set has at least linear translation loss. The
test x ↦ ⟪x,z⟫ avoids a perimeter or trace regularity assumption. -/
theorem shift_flag (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (sq : Square (flag Ω)) (ne : Ω.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : E, ‖z‖ ≤ 1 → ‖z‖ ≤ C * shift univ (flag Ω) z := by
  obtain ⟨t, ht⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp bounded
  let R := max 1 t
  have hr : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have vol : 0 < volume.real Ω := ENNReal.toReal_pos
    (o.measure_pos volume ne).ne' bounded.measure_lt_top.ne
  refine ⟨(R+1) / volume.real Ω, by positivity, fun z hz => ?_⟩
  rcases (norm_nonneg z).eq_or_lt with zero | pos
  · rw [← zero]
    exact mul_nonneg (by positivity) (shift_nonneg _ _ _)
  let J := Ω.indicator (fun x => ⟪x,z⟫)
  have m : Continuous (fun x : E => ⟪x,z⟫) := continuous_id.inner continuous_const
  have j : Integrable J := ((m.continuousOn.integrableOn_compact
    bounded.isCompact_closure).mono_set subset_closure).integrable_indicator o.measurableSet
  have left : Integrable (Ω.indicator (fun _ => ‖z‖ ^ 2)) :=
    (integrableOn_const bounded.measure_lt_top.ne).integrable_indicator o.measurableSet
  have right := ((sq.integrable MeasurableSet.univ z).const_mul ((R+1) * ‖z‖)).add
    ((j.comp_add_right z).sub j)
  have bd (x : E) (hx : x ∈ Ω) : |⟪x,z⟫| ≤ R * ‖z‖ := by
    have bound : ‖x‖ ≤ t := by simpa using mem_closedBall.mp (ht hx)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (bound.trans (le_max_right _ _)) pos.le)
  have h := integral_mono left right (by
    intro x
    by_cases hx : x ∈ Ω
    · by_cases hy : x+z ∈ Ω
      · simp [J, flag, increment, hx, hy, inner_add_left]
      · have h₁ := (le_abs_self _).trans (bd x hx)
        simp [J, flag, increment, hx, hy]
        nlinarith
    · by_cases hy : x+z ∈ Ω
      · have h₁ := (neg_le_abs _).trans (bd (x+z) hy)
        simp [J, flag, increment, hx, hy]
        nlinarith
      · simp [J, flag, increment, hx, hy])
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_indicator o.measurableSet, setIntegral_const, smul_eq_mul,
    integral_add ((sq.integrable MeasurableSet.univ z).const_mul ((R+1) * ‖z‖))
      ((j.comp_add_right z).sub' j), integral_const_mul, integral_sub (j.comp_add_right z) j,
    integral_add_right_eq_self, sub_self, add_zero] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ vol]
  apply le_of_mul_le_mul_right _ pos
  unfold shift
  linarith only [h]

def firstMoment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℝ → ℝ) (δ : ℝ) (z : E) :=
  scaled (finrank ℝ E) k δ ‖z‖ * ‖z‖

omit [MeasurableSpace E] [BorelSpace E] in
theorem moment_scale (k : ℝ → ℝ) (h : 0 < δ) (z : E) :
    firstMoment E k δ z = (k ‖δ⁻¹ • z‖ * ‖δ⁻¹ • z‖) / δ ^ (finrank ℝ E + 1) := by
  unfold firstMoment scaled
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le, ← div_eq_inv_mul,
    pow_add, pow_add]
  field_simp

theorem moment_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h : 0 < δ) :
    (∫ z : E, firstMoment E k δ z) = (∫ z : E, k ‖z‖ * ‖z‖) / δ := by
  let F := fun z : E => k ‖z‖ * ‖z‖
  simp_rw [moment_scale k h]
  rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume F h.le,
    smul_eq_mul, pow_add, pow_one]
  change δ ^ finrank ℝ E * (∫ z, F z) / _ = (∫ z, F z) / δ
  field_simp

end

/-- The first moment is a consequence of conforming P0 elements.
In fact one nonzero constant on Ω at one horizon suffices. -/
theorem first_of_p0 (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (ne : Ω.Nonempty) (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (h : δ ∈ Ioc (0 : ℝ) 1) (step : Trial Ω k δ (flag Ω)) :
    Integrable (fun z : E => k ‖z‖ * ‖z‖) := by
  obtain ⟨a,c,core⟩ := core_of_profile p mono
  obtain ⟨C,hC,b⟩ := shift_flag o bounded step.square ne
  have i := ((trial_iff core o.measurableSet p h.1).mp step).finite
  have m : Measurable (firstMoment E k δ) :=
    (((p.measurable.comp (measurable_norm.div_const δ)).div_const _).mul measurable_norm)
  have hs : Integrable (firstMoment E k δ) := by
    apply (Integrable.const_mul i C).mono' m.aestronglyMeasurable
    filter_upwards with z
    unfold firstMoment
    rw [Real.norm_of_nonneg (mul_nonneg (scaled_pos p h.1 z) (norm_nonneg z))]
    by_cases small : ‖z‖ ≤ 1
    · rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (b z small) (scaled_pos p h.1 z)
    · have far := h.2.trans_lt (lt_of_not_ge small)
      simp [scaled, p.cutoff _ ((one_lt_div h.1).mpr far)]
  have pos := h.1
  apply ((hs.comp_smul pos.ne').mul_const (δ ^ (finrank ℝ E + 1))).congr
  filter_upwards with z
  rw [moment_scale k pos, inv_smul_smul₀ pos.ne', div_mul_cancel₀ _ (by positivity)]

omit [Nontrivial E] in
theorem scaled_first (m : Integrable (fun z : E => k ‖z‖ * ‖z‖)) (h : 0 < δ) :
    Integrable (firstMoment E k δ) := by
  apply ((m.comp_smul (inv_ne_zero h.ne')).div_const (δ ^ (finrank ℝ E + 1))).congr
  exact Eventually.of_forall fun z => (moment_scale k h z).symm

#print axioms first_of_p0

end NonLocalLib.Application.N2
