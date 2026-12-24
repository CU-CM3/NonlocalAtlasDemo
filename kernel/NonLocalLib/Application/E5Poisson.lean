module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# E5 · Boundary positivity from the integrated normal law

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1, Theorem
5.2, PDF pp. 17–18. A conditional variant using mass conservation,
the Poisson formula and an integrated version of the dynamic boundary
law (2.1). For m ≠ 1, a comparison with rescaled solutions precludes
an isolated boundary zero. A zero interval would have zero averaged
normal slope by the equation, yet the Poisson formula gives strictly
positive slope. No local derivative of u is assumed at a zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Poisson
open MeasureTheory Real Filter Set Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {u : ℝ → X → ℝ} {w : ℝ → X → ℝ → ℝ}
    {f : X → ℝ} {A β m a b t C : ℝ}

/-- In dimension N take β=(N+1)/2 and A the Poisson normalization. -/
def kernel (A β y : ℝ) (x z : X) :=
  A * y / (‖x - z‖ ^ 2 + y ^ 2) ^ β

def sectionWeight (A β : ℝ) (z : X) := A / (1 + ‖z‖ ^ 2) ^ β

/-- The Poisson average in unit-height coordinates. -/
def mean (μ : Measure X) (A β : ℝ) (f : X → ℝ) (x : X) (y : ℝ) :=
  ∫ z, sectionWeight A β z * f (x - y • z) ∂μ

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem kernel_pos (hA : 0 < A) (β : ℝ) {y : ℝ} (hy : 0 < y) (x z : X) :
    0 < kernel A β y x z :=
  div_pos (mul_pos hA hy) (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)) _)

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem linear_floor (hA : 0 < A) (hb : 0 < β) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1)
    (x z : X) : y * kernel A β 1 x z ≤ kernel A β y x z := by
  unfold kernel
  rw [← mul_div_assoc,mul_one,mul_comm y A]
  exact div_le_div_of_nonneg_left (mul_pos hA hy).le
    (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)) _)
    (rpow_le_rpow (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_le_add_right (pow_le_pow_left₀ hy.le hy' 2) _) hb.le)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
theorem positive_integral (hf : 0 ≤ᵐ[μ] f) (mass : 0 < ∫ z, f z ∂μ)
    {P : X → ℝ} (hp : ∀ z, 0 < P z) (hi : Integrable (fun z => P z * f z ^ m) μ) :
    0 < ∫ z, P z * f z ^ m ∂μ := by
  have hn : 0 ≤ᵐ[μ] (fun z => P z * f z ^ m) := by
    filter_upwards [hf] with z hz
    exact mul_nonneg (hp z).le (rpow_nonneg hz _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro h0
  have hz : f =ᵐ[μ] 0 := by
    filter_upwards [hf,(integral_eq_zero_iff_of_nonneg_ae hn hi).mp h0.symm] with z h1 h2
    exact le_antisymm (le_of_not_gt (fun h => (mul_pos (hp z) (rpow_pos_of_pos h m)).ne' h2)) h1
  rw [integral_congr_ae hz] at mass
  simp at mass

/-- Continuity of averages at the boundary follows by domination. -/
theorem mean_cont (hi : Integrable (sectionWeight A β) μ) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ C) (x : X) : Continuous (mean μ A β f x) := by
  refine continuous_of_dominated (fun y => hi.aestronglyMeasurable.mul
    (hf.comp (continuous_const.sub (continuous_const.smul continuous_id'))).aestronglyMeasurable)
    ?_ (hi.norm.mul_const C) ?_
  · intro y
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · filter_upwards with z
    exact continuous_const.mul (hf.comp (continuous_const.sub (continuous_id'.smul continuous_const)))

/-- The last field is the integrated normal law after Poisson smoothing.
In unit-height coordinates the average is convolution by P_y. -/
structure Solution (μ : Measure X) (A β m : ℝ) (f : X → ℝ) (u : ℝ → X → ℝ)
    (w : ℝ → X → ℝ → ℝ) : Prop where
  constant : 0 < A
  power : 0 < β
  exponent : 0 < m
  initial : 0 ≤ᵐ[μ] f
  mass : ∀ t > 0, (∫ z, u t z ∂μ) = ∫ z, f z ∂μ
  positive : ∀ t > 0, ∀ x, 0 ≤ u t x
  finite : ∀ t > 0, Integrable (u t) μ
  regular : ∀ t > 0, Continuous (u t)
  bounded : ∀ t > 0, ∃ C, ∀ x, ‖u t x‖ ≤ C
  scaling : ∀ k : ℝ, 1 ≤ k → ∀ t > 0, ∀ x, u t x ≤ k * u (k ^ (m - 1) * t) x
  linear : m = 1 → ∀ t > 0, ∀ x,
    Integrable (fun z => kernel A β t x z * f z) μ ∧
    u t x = ∫ z, kernel A β t x z * f z ∂μ
  trace : ∀ t > 0, ∀ x, w t x 0 = u t x ^ m
  unit : Integrable (sectionWeight A β) μ
  poisson : ∀ t > 0, ∀ x y, 0 < y →
    Integrable (fun z => kernel A β y x z * (u t z) ^ m) μ ∧
    w t x y = ∫ z, kernel A β y x z * (u t z) ^ m ∂μ
  time : ∀ a b : ℝ, 0 < a → a < b → ∀ x y, 0 ≤ y →
    IntegrableOn (fun t => w t x y) (Icc a b)
  normal : ∀ a b : ℝ, 0 < a → a < b → ∀ x y, 0 < y →
    (∫ t in Icc a b, w t x y) - (∫ t in Icc a b, w t x 0) =
      ∫ s in Icc 0 y, mean μ A β (u b) x s - mean μ A β (u a) x s

variable (h : Solution μ A β m f u w)
include h

omit [BorelSpace X] in
theorem positive_inside (mass : 0 < ∫ z, f z ∂μ) (ht : 0 < t) (x : X) {y : ℝ}
    (hy : 0 < y) : 0 < w t x y := by
  obtain ⟨hi,hw⟩ := h.poisson _ ht x y hy
  rw [hw]
  exact positive_integral (Eventually.of_forall (h.positive _ ht))
    ((h.mass _ ht).symm ▸ mass) (kernel_pos h.constant _ hy x) hi

omit [BorelSpace X] in
theorem floor_inside (ht : 0 < t) (x : X) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    y * w t x 1 ≤ w t x y := by
  obtain ⟨hi,hw⟩ := h.poisson _ ht x y hy
  obtain ⟨hi',hw'⟩ := h.poisson _ ht x 1 zero_lt_one
  rw [hw,hw',← integral_const_mul]
  apply integral_mono (hi'.const_mul _) hi
  intro z
  dsimp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (linear_floor h.constant h.power hy hy' x z)
    (rpow_nonneg (h.positive _ ht z) _)

omit [BorelSpace X] in
theorem positive_average (mass : 0 < ∫ z, f z ∂μ) (ha : 0 < a) (hab : a < b) (x : X) :
    0 < ∫ t in Icc a b, w t x 1 := by
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun t => w t x 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (positive_inside h mass (ha.trans_le ht.1) x zero_lt_one).le
  rw [integral_pos_iff_support_of_nonneg_ae hn (h.time _ _ ha hab x 1 zero_le_one)]
  have hv : 0 < volume (Icc a b) := by
    rw [volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  refine lt_of_lt_of_le ?_ (measure_mono (show Icc a b ⊆ Function.support (fun t => w t x 1) from
    fun _ ht => (positive_inside h mass (ha.trans_le ht.1) x zero_lt_one).ne'))
  simpa only [Measure.restrict_apply measurableSet_Icc, inter_self] using hv

theorem no_zero_interval (mass : 0 < ∫ z, f z ∂μ) (ha : 0 < a) (hab : a < b) (x : X) :
    ¬ ∀ t ∈ Icc a b, u t x = 0 := by
  intro bad
  have hb := ha.trans hab
  let D := ∫ t in Icc a b, w t x 1
  let F := fun s => mean μ A β (u b) x s - mean μ A β (u a) x s
  have hD : 0 < D := positive_average h mass ha hab x
  obtain ⟨_,ba⟩ := h.bounded _ ha
  obtain ⟨_,bb⟩ := h.bounded _ hb
  have cf : Continuous F :=
    (mean_cont h.unit (h.regular _ hb) bb x).sub (mean_cont h.unit (h.regular _ ha) ba x)
  have hf0 : F 0 = 0 := by
    simp [F,mean,bad _ (left_mem_Icc.mpr hab.le),bad _ (right_mem_Icc.mpr hab.le)]
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), F s < D / 2 :=
    cf.continuousAt.eventually (eventually_lt_nhds (hf0.trans_lt (half_pos hD)))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp he
  let y := min 1 (δ / 2)
  have hy : 0 < y := lt_min zero_lt_one (half_pos hδ)
  have hy' : y ≤ 1 := min_le_left _ _
  have hbound : (∫ s in Icc 0 y, F s) ≤ y * (D / 2) := by
    calc
      _ ≤ ∫ _s in Icc 0 y, D / 2 := by
        apply setIntegral_mono_on cf.integrableOn_Icc
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        intro s hs
        apply le_of_lt
        apply hδ'
        rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
        exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
      _ = _ := by rw [setIntegral_const,volume_real_Icc,sub_zero,max_eq_left hy.le,smul_eq_mul]
  have hz : (∫ t in Icc a b, w t x 0) = 0 := by
    calc
      _ = ∫ _t in Icc a b, (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Icc ?_
        intro s hs
        dsimp
        rw [h.trace _ (ha.trans_le hs.1), bad s hs,zero_rpow h.exponent.ne']
      _ = 0 := by simp
  have hlo : y * D ≤ ∫ s in Icc 0 y, F s := by
    dsimp [D,F]
    rw [← h.normal a b ha hab x y hy,hz,sub_zero,← integral_const_mul]
    apply setIntegral_mono_on ((h.time _ _ ha hab x 1 zero_le_one).const_mul _)
      (h.time _ _ ha hab x y hy.le) measurableSet_Icc
    intro s hs
    exact floor_inside h (ha.trans_le hs.1) x hy hy'
  exact (mul_lt_mul_of_pos_left (half_lt_self hD) hy).not_ge (hlo.trans hbound)

omit [BorelSpace X] in
theorem scale_zero {s : ℝ} (hs : 0 < s) (ht : 0 < t) (hm : m ≠ 1)
    (hk : 1 ≤ (t / s) ^ (m - 1)⁻¹) (x : X) (hz : u t x = 0) : u s x = 0 := by
  have hu := h.scaling _ hk s hs x
  rw [rpow_inv_rpow (div_pos ht hs).le (sub_ne_zero.mpr hm),div_mul_cancel₀ _ hs.ne',
    hz,mul_zero] at hu
  exact le_antisymm hu (h.positive _ hs x)

theorem positive_trace (mass : 0 < ∫ z, f z ∂μ) (ht : 0 < t) (x : X) : 0 < u t x := by
  rcases lt_trichotomy m 1 with hm|hm|hm
  · refine lt_of_le_of_ne (h.positive _ ht x) ?_
    intro hz
    apply no_zero_interval h mass ht (lt_add_of_pos_right t zero_lt_one) x
    intro s hs
    have hp := ht.trans_le hs.1
    exact scale_zero h hp ht hm.ne (one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos ht hp)
      ((div_le_one hp).mpr hs.1) (inv_nonpos.mpr (sub_nonpos.mpr hm.le))) x hz.symm
  · obtain ⟨hi,eq⟩ := h.linear hm t ht x
    rw [eq]
    have hh := positive_integral (m := 1) h.initial mass (kernel_pos h.constant β ht x)
      (by simpa using hi)
    simpa using hh
  · refine lt_of_le_of_ne (h.positive _ ht x) ?_
    intro hz
    apply no_zero_interval h mass (half_pos ht) (half_lt_self ht) x
    intro s hs
    have hp := (half_pos ht).trans_le hs.1
    exact scale_zero h hp ht hm.ne' (one_le_rpow ((one_le_div hp).mpr hs.2)
      (inv_nonneg.mpr (sub_nonneg.mpr hm.le))) x hz.symm

-- claim: E5-t5-2@2
/-- Conditional positivity for the harmonic extension. Positive
mass yields strict positivity in the open half-space and at every
boundary point. Zero mass gives the identically zero representative.
The integrated normal identity is assumed separately from weak testing. -/
theorem positivity [μ.IsOpenPosMeasure] :
    ((0 < ∫ z, f z ∂μ) → ∀ t > 0, ∀ x, 0 < u t x ∧ ∀ y ≥ 0, 0 < w t x y) ∧
    ((∫ z, f z ∂μ) = 0 → ∀ t > 0, ∀ x, u t x = 0 ∧ ∀ y ≥ 0, w t x y = 0) := by
  constructor
  · intro mass t ht x
    have hp := positive_trace h mass ht x
    refine ⟨hp, ?_⟩
    intro y hy
    rcases hy.eq_or_lt with rfl | hy'
    · rw [h.trace _ ht]
      exact rpow_pos_of_pos hp _
    · exact positive_inside h mass ht x hy'
  · intro mass t ht x
    have hz (z : X) : u t z = 0 := by
      by_contra ne
      have hp := integral_pos_of_integrable_nonneg_ne_zero (h.regular _ ht)
        (h.finite _ ht) (h.positive _ ht) ne
      rw [h.mass _ ht,mass] at hp
      exact lt_irrefl _ hp
    refine ⟨hz x, ?_⟩
    intro y hy
    rcases hy.eq_or_lt with rfl | hy'
    · rw [h.trace _ ht,hz,zero_rpow h.exponent.ne']
    · rw [(h.poisson _ ht x y hy').2]
      simp [hz,zero_rpow h.exponent.ne']

#print axioms positivity

end NonLocalLib.Application.E5Poisson
