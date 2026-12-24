module

public import NonLocalLib.Kernel.NeumannResponse
public import NonLocalLib.Kernel.BondGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the physical nonlocal Neumann equation

Both variables of the bilinear form stay in the open unit interval.
The centered probe belongs to the mean-zero energy space. Translation
at fixed displacement moves one difference onto the probe, and the
paired quadratic bound permits Fubini even for singular profiles.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set Filter Topology
open scoped Classical ContDiff RealInnerProductSpace

namespace NonLocalLib.Kernel.Neumann

open BondScale Isotropic ReflectedLoad

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

structure Trial (k : ℝ → ℝ) (h : ℝ) (u : ℝ → ℝ) : Prop where
  square : Square u
  outside : ∀ x ∉ J, u x = 0
  zero : (∫ x in J, u x) = 0
  finite : FiniteEnergy J u k h

/-- Weak solution in measurable zero-extension representatives. -/
structure Solution (k : ℝ → ℝ) (h : ℝ) (f u : ℝ → ℝ) : Prop extends Trial k h u where
  weak : ∀ v, Trial k h v → bilinear J k h u v = ∫ x in J, f x * v x

def test (q : ℝ → ℝ) := (J).indicator (center (probe q))

variable {u q f k : ℝ → ℝ} {M h x : ℝ}

theorem Bounds.lipschitz (b : Bounds q M) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    |probe q y - probe q x| ≤ M * |y - x| := by
  have hi (t : ℝ) (ht : t ∈ J) : ‖slope q t‖ ≤ M := by
    have r := b.slope_lip 0 t
    rw [(endpoints b.cont).1, sub_zero, sub_zero, abs_of_pos ht.1] at r
    rw [Real.norm_eq_abs]
    exact r.trans (mul_le_of_le_one_right b.pos ht.2.le)
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (probe_deriv b.cont t).hasDerivWithinAt) hi hx hy

theorem test_square (hq : Continuous q) : Square (test q) := by
  have cont := center_continuous (probe_continuous hq)
  obtain ⟨A, upper⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    cont.continuousOn
  exact square_on cont.measurable (fun x hx => by
    rw [← Real.norm_eq_abs]
    exact upper x (Ioo_subset_Icc_self hx))

theorem test_val (q : ℝ → ℝ) (hx : x ∈ J) : test q x = center (probe q) x :=
  indicator_of_mem hx _

theorem shift_control (b : Bounds q M) (s : ℝ) :
    shift J (test q) s ≤ M ^ 2 * s ^ 2 := by
  have hi := (test_square b.cont).integrable (show MeasurableSet J from measurableSet_Ioo) s
  have one : Integrable ((J).indicator (fun _ => M ^ 2 * s ^ 2)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  unfold shift
  apply le_trans (integral_mono hi one _)
  · rw [integral_indicator measurableSet_Ioo, setIntegral_const]
    simp [Measure.real, Real.volume_Ioo]
  intro x
  by_cases hx : x ∈ J
  · rw [indicator_of_mem hx]
    by_cases hy : x + s ∈ J
    · simp only [increment, hx, hy, and_self, ↓reduceIte, test_val q hx, test_val q hy, center,
        sub_sub_sub_cancel_right]
      have h := b.lipschitz hx hy
      rw [add_sub_cancel_left] at h
      simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    · simp only [increment, hy, and_false, ↓reduceIte, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg M) (sq_nonneg s)
  · simp only [increment, hx, false_and, ↓reduceIte, zero_pow (by decide : 2 ≠ 0),
      indicator_of_notMem hx, le_refl]

theorem test_trial (p : Profile ℝ k) (b : Bounds q M) (hh : 0 < h) :
    Trial k h (test q) := by
  have hu := test_square b.cont
  refine ⟨hu, fun _ hx => indicator_of_notMem hx _, ?_, ?_⟩
  · apply Eq.trans _ (zero_mean (probe_continuous b.cont))
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx => test_val q hx)
  · have m : Measurable (fun s => weight k h s * shift J (test q) s) :=
      (weight_meas p h).mul (hu.meas_shift measurableSet_Ioo)
    unfold FiniteEnergy
    simp only [finrank_self, Real.norm_eq_abs]
    apply ((finite_moment p hh).const_mul (M ^ 2)).mono' m.aestronglyMeasurable
    filter_upwards with s
    change ‖weight k h s * shift J (test q) s‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg p hh s) (shift_nonneg _ _ _))]
    exact (mul_le_mul_of_nonneg_left (shift_control b s)
      (weight_nonneg p hh s)).trans_eq (by unfold moment; ring)

/-- A discrete integration by parts at one displacement. -/
theorem summation_by_parts (hu : Square u) (hq : Continuous q) (s : ℝ) :
    (∫ x, increment J u s x * increment J (test q) s x) = ∫ x in J, u x * pair q x s := by
  let F (a x : ℝ) := -(u x * increment J (test q) a x)
  have vi := test_square hq
  have i (a : ℝ) : Integrable (F a) := by
    have inc : Square (increment J (test q) a) :=
      ⟨(vi.meas measurableSet_Ioo).comp (measurable_const.prodMk measurable_id),
        vi.integrable measurableSet_Ioo a⟩
    exact (hu.product inc).neg
  have eq (x) : increment J u s x * increment J (test q) s x = F s x + F (-s) (x + s) := by
    by_cases hx : x ∈ J <;> by_cases hy : x + s ∈ J <;>
      simp only [F, increment, add_neg_cancel_right, hx, hy, false_and, and_false, and_self,
        ↓reduceIte] <;> ring
  simp_rw [eq]
  rw [integral_add (i s) ((i (-s)).comp_add_right s),
    integral_add_right_eq_self (F (-s)) s, ← integral_add (i s) (i (-s)),
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ J
  · have identity (a : ℝ) : F a x = u x * edge q x a := by
      by_cases hy : x + a ∈ J
      · simp only [F, increment, hx, hy, and_self, ↓reduceIte, test_val q hx, test_val q hy,
          center, edge]
        ring
      · simp only [F, increment, edge, hy, and_false, ↓reduceIte, mul_zero, neg_zero]
    rw [identity, identity, indicator_of_mem hx, pair, mul_add]
  · simp only [F, increment, hx, false_and, ↓reduceIte, mul_zero, neg_zero, zero_add,
      indicator_of_notMem hx]

theorem tested_form (p : Profile ℝ k) (b : Bounds q M) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hu : Trial k h u) :
    bilinear J k h u (test q) = ∫ x in J, u x * response k q h x := by
  have v := test_trial p b hh.1
  rw [bilinear_shift measurableSet_Ioo p hh.1 hu.square v.square hu.finite v.finite]
  simp_rw [summation_by_parts hu.square b.cont, finrank_self, Real.norm_eq_abs]
  have mf : Measurable (fun z : ℝ × ℝ => u z.1 * (weight k h z.2 * pair q z.1 z.2)) :=
    (hu.square.measurable.comp measurable_fst).mul
      (((weight_meas p h).comp measurable_snd).mul (pair_meas b.cont))
  have i : Integrable (fun z : ℝ × ℝ => u z.1 * (weight k h z.2 * pair q z.1 z.2))
      (Measure.prod μ volume) := by
    have a : Integrable u μ := hu.square.on_finite measure_Ioo_lt_top.ne
    apply (a.norm.mul_prod ((finite_moment p hh.1).const_mul (5 * M))).mono' mf.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo))] with z hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (kernel_bound p b hh hx z.2) (norm_nonneg _)
  unfold response
  simp_rw [← integral_const_mul]
  conv_rhs => rw [integral_integral_swap i]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with x
  unfold weight
  ring

theorem Solution.energy (a : Solution k h f u) :
    form J J u k h = ∫ x in J, f x * u x := by
  rw [← BondScale.diagonal, a.weak u a.toTrial]

theorem Solution.tested (a : Solution k h f u) (p : Profile ℝ k)
    (hh : h ∈ Ioc (0 : ℝ) 1) (smooth : ContDiff ℝ ∞ q) (supp : HasCompactSupport q) :
    (∫ x in J, u x * response k q h x) = ∫ x in J, f x * test q x := by
  obtain ⟨M, b⟩ := bounds smooth supp
  rw [← tested_form p b hh a.toTrial]
  exact a.weak _ (test_trial p b hh.1)

end NonLocalLib.Kernel.Neumann
