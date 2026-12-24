module

public import NonLocalLib.Application.F10Smooth
public import NonLocalLib.Application.F5Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

/-!
# F10 · integrability across the Lipschitz interface

A radial quadratic cost controls the energy everywhere. For the
exterior flux in L¹ there is only one power of the increment. The
missing power comes from the measure of the translated boundary layer.
-/

namespace NonLocalLib.Application.F10BoundaryCost
open MeasureTheory Set Filter NonLocalLib.Application.F5 NonLocalLib.Application.F10Graph
open NonLocalLib.Application.F10Smooth NonLocalLib.Application.F10Poincare NonLocalLib.Application.F5Stability
open NonLocalLib.Application.F7Charts
open scoped ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)} {s : ℝ}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)

def major (Ω : Set R) (s : ℝ) :=
  (Ω ×ˢ (univ : Set R)).indicator (fun z => cost s (z.2-z.1))

def crossing (Ω : Set R) (s : ℝ) :=
  (Ω ×ˢ Ωᶜ).indicator (fun z => weight s (z.2-z.1) * stepSize (z.2-z.1))

omit [NeZero n] in
theorem add_shift (x y : R) : x + (y-x) = y := by abel

omit [NeZero n] in
theorem kernel_eq (s : ℝ) (z : R × R) : kernel s z = weight s (z.2-z.1) := by
  rw [kernel, weight, norm_sub_rev]

omit [NeZero n] in
theorem swapped (s : ℝ) (z : R × R) : kernel s z.swap = kernel s z := by
  simp only [kernel, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2 z.1]

omit [NeZero n] in
theorem incident_meas (ho : MeasurableSet Ω) : MeasurableSet (incident Ω) :=
  (measurable_fst ho).union (measurable_snd ho)

omit [NeZero n] in
theorem gradient_meas {u : R → ℝ} (ho : MeasurableSet Ω) (hu : Measurable u) :
    Measurable (gradient Ω s u) := by
  have hm : Measurable (rate Ω s) := by
    refine Measurable.indicator ?_ (incident_meas ho)
    unfold kernel
    fun_prop
  exact hm.mul ((hu.comp measurable_fst).sub (hu.comp measurable_snd))

omit [NeZero n] in
theorem via_shear {F : R × R → ℝ} (hm : Measurable F) {A : ℝ≥0∞} (ha : A ≠ ∞)
    (hi : Integrable (cost s : R → ℝ))
    (h : ∀ z : R, (∫⁻ x : R, ‖F (x,x+z)‖ₑ) ≤ A * ‖cost s z‖ₑ) :
    Integrable F ν := by
  refine ⟨hm.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  have hswap : (∫⁻ p, ‖F p‖ₑ ∂ν) = ∫⁻ z : R, ∫⁻ x : R, ‖F (x,x+z)‖ₑ := by
    rw [lintegral_prod _ hm.eNorm.aemeasurable,
      lintegral_lintegral_swap (μ := volume) (f := fun z x : R => ‖F (x,x+z)‖ₑ)
        (by unfold Function.uncurry; fun_prop)]
    refine lintegral_congr fun x => ?_
    exact (lintegral_add_left_eq_self (fun y => ‖F (x,y)‖ₑ) x).symm
  rw [hswap]
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_const_mul' _ _ ha]
  exact ENNReal.mul_lt_top ha.lt_top hi.hasFiniteIntegral

theorem major_integrable (hs : 0 < s) (h1 : s < 1) (hb : Bornology.IsBounded Ω)
    (ho : MeasurableSet Ω) : Integrable (major Ω s) ν := by
  refine via_shear (s := s) (A := volume Ω) ?_ hb.measure_lt_top.ne (cost_integrable hs h1) fun z => ?_
  · unfold major
    refine Measurable.indicator ?_ (ho.prod MeasurableSet.univ)
    unfold cost weight stepSize
    fun_prop
  have eq (x : R) : ‖major Ω s (x,x+z)‖ₑ =
      Ω.indicator (fun _ => ‖cost s z‖ₑ) x := by
    by_cases hx : x ∈ Ω <;> simp [major, indicator, hx]
  simp_rw [eq]
  rw [lintegral_indicator_const ho, mul_comm]

theorem crossing_integrable (hs : 0 < s) (h1 : s < 1) (hb : Bornology.IsBounded Ω)
    (hΩ : LipschitzBoundary Ω) : Integrable (crossing Ω s) ν := by
  have ho := hΩ.1.measurableSet
  obtain ⟨L,hl,h⟩ := NonLocalLib.Application.F5Finite.lost_bound hb hΩ
  let A := ENNReal.ofReal L + volume Ω
  refine via_shear (s := s) ?_ (A := A)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hb.measure_lt_top.ne⟩)
    (cost_integrable hs h1) fun z => ?_
  · unfold crossing
    refine Measurable.indicator ?_ (ho.prod ho.compl)
    unfold weight stepSize
    fun_prop
  have hm : MeasurableSet (lost Ω z) :=
    ho.inter ((measurable_id.add_const z) ho.compl)
  have eq (x : R) : ‖crossing Ω s (x,x+z)‖ₑ =
      (lost Ω z).indicator (fun _ => ‖weight s z * stepSize z‖ₑ) x := by
    by_cases h : x ∈ lost Ω z
    · rw [crossing, indicator_of_mem (show (x,x+z) ∈ Ω ×ˢ Ωᶜ from h), indicator_of_mem h,
        add_sub_cancel_left]
    rw [crossing, indicator_of_notMem (show (x,x+z) ∉ Ω ×ˢ Ωᶜ from h),
      indicator_of_notMem h, eNorm_zero]
  have hlost : volume (lost Ω z) ≤ A * ENNReal.ofReal (stepSize z) := by
    by_cases hz : ‖z‖ ≤ 1
    · rw [stepSize, min_eq_left hz]
      refine (h z).trans ?_
      rw [ENNReal.ofReal_mul hl]
      exact mul_le_mul_left (le_self_add : ENNReal.ofReal L ≤ A) _
    rw [stepSize, min_eq_right (le_of_not_ge hz), ENNReal.ofReal_one, mul_one]
    exact (measure_mono (show lost Ω z ⊆ Ω from fun _ h => h.1)).trans le_add_self
  simp_rw [eq]
  rw [lintegral_indicator_const hm]
  refine (mul_le_mul_right hlost _).trans ?_
  rw [Real.eNorm_eq_ofReal (mul_nonneg (weight_nonneg _ _) (step_nonneg _)),
    Real.eNorm_eq_ofReal (cost_nonneg s z), cost, sq, ← mul_assoc (weight s z),
    ENNReal.ofReal_mul (mul_nonneg (weight_nonneg s z) (step_nonneg z)), mul_left_comm]

theorem admissible_smooth {M : ℝ} {ψ : R → ℝ} (hs : 0 < s) (h1 : s < 1)
    (hb : Bornology.IsBounded Ω) (ho : MeasurableSet Ω) (hψ : Bounds Ω ψ M) :
    admissible Ω s ψ := by
  refine ⟨hψ.meas,?_,?_⟩
  · refine (memLp_indicator_const 2 ho.nullMeasurableSet M (Or.inr hb.measure_lt_top.ne)).mono
      (hψ.meas.indicator ho).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases h : x ∈ Ω
    · simpa [h, Real.norm_eq_abs, abs_of_nonneg hψ.nonneg] using hψ.bound x
    simp [h]
  have hi := major_integrable hs h1 hb ho
  have hm := gradient_meas (s := s) ho hψ.meas
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ((hi.add hi.swap).const_mul (M^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  have pos (z : R × R) : 0 ≤ major Ω s z :=
    indicator_nonneg (fun _ _ => cost_nonneg _ _) _
  have row (z : R × R) (hx : z.1 ∈ Ω) :
      kernel s z * (ψ z.1 - ψ z.2)^2 ≤ M^2 * major Ω s z := by
    have hu := hψ.first z.1 hx (z.2-z.1)
    rw [add_shift] at hu
    have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs, mul_pow] at hh
    rw [kernel_eq, major, indicator_of_mem (show z ∈ Ω ×ˢ (univ : Set R)
      from ⟨hx,mem_univ _⟩), cost, mul_left_comm (M^2)]
    exact mul_le_mul_of_nonneg_left hh (weight_nonneg _ _)
  filter_upwards with z
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (sq_nonneg (gradient Ω s ψ z))]
  by_cases hz : z ∈ incident Ω
  · rw [gradient, rate, indicator_of_mem hz, mul_pow, Real.sq_sqrt
      (show 0 ≤ kernel s z by rw [kernel_eq]; exact weight_nonneg _ _)]
    rcases hz with h|h
    · exact (row z h).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (pos z.swap)) (sq_nonneg _))
    have b := row z.swap h
    rw [swapped, Prod.fst_swap, Prod.snd_swap, sub_sq_comm] at b
    exact b.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pos z)) (sq_nonneg _))
  simp only [gradient,rate, indicator_of_notMem hz,zero_mul,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (pos z) (pos z.swap))

end NonLocalLib.Application.F10BoundaryCost

/-!
# F10 · symmetric integration of the incident-pair form

The multipliers min(m |z|², 1) increase to one off the diagonal and
give integrable directed kernels for each m. Symmetrizing before sending
m to infinity uses the second differences of the lift.
-/

namespace NonLocalLib.Application.F10Cuts
open MeasureTheory Set Filter Topology NonLocalLib.Application.F5 NonLocalLib.Application.F10Graph
open NonLocalLib.Application.F10Smooth NonLocalLib.Application.F10BoundaryCost
open scoped ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)} {s M : ℝ} {ψ : Space n → ℝ}

local notation "R" => Space n

def mask (m : ℕ) (z : R) := min ((m:ℝ) * stepSize z ^ 2) 1

def row (s : ℝ) (ψ : R → ℝ) (x z : R) := weight s z * (ψ x - ψ (x+z))

def lap (s : ℝ) (ψ : R → ℝ) (x : R) := ∫ z, weight s z * evenDiff ψ x z

def cut (s : ℝ) (ψ : R → ℝ) (m : ℕ) (x : R) := ∫ z, mask m z * row s ψ x z

omit [NeZero n] in
theorem mask_mem (m : ℕ) (z : R) : mask m z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩

omit [NeZero n] in
theorem mask_neg (m : ℕ) (z : R) : mask m (-z) = mask m z := by
  simp [mask, stepSize]

omit [NeZero n] in
theorem mask_norm (m : ℕ) (z : R) (a : ℝ) : ‖mask m z * a‖ ≤ ‖a‖ := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mask_mem m z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (mask_mem m z).2

omit [NeZero n] in
theorem mask_eventually {z : R} (hz : z ≠ 0) : ∀ᶠ m in atTop, mask m z = 1 := by
  have h : 0 < stepSize z := lt_min (norm_pos_iff.mpr hz) zero_lt_one
  have hp : 0 < stepSize z ^ 2 := sq_pos_of_pos h
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / stepSize z ^ 2)
  filter_upwards [eventually_ge_atTop k] with m hm
  exact min_eq_right ((div_lt_iff₀ hp).mp (hk.trans_le (by exact_mod_cast hm))).le

omit [NeZero n] in
theorem mask_limit {z : R} {a : ℝ} (ha : z = 0 → a = 0) :
    Tendsto (fun m => mask m z * a) atTop (𝓝 a) := by
  by_cases hz : z = 0
  · simp [ha hz]
  apply tendsto_const_nhds.congr'
  filter_upwards [mask_eventually hz] with m hm
  rw [hm,one_mul]

omit [NeZero n] in
theorem masked_row_bound (hψ : Bounds Ω ψ M) (s : ℝ) (x : R) (m : ℕ) (z : R) :
    ‖mask m z * row s ψ x z‖ ≤ (m:ℝ) * (2*M) * cost s z := by
  rw [row, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mask_mem m z).1,
    abs_of_nonneg (weight_nonneg _ _)]
  have h := (abs_sub (ψ x) (ψ (x+z))).trans (add_le_add (hψ.bound _) (hψ.bound _))
  rw [← two_mul] at h
  have hw := weight_nonneg s z
  exact (mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left h hw)
    (mul_nonneg hw (abs_nonneg _)) (by positivity)).trans (by unfold cost; exact le_of_eq (by ring))

omit [NeZero n] in
theorem even_bound (hψ : Bounds Ω ψ M) (s : ℝ) {x : R} (hx : x ∈ Ω) (z : R) :
    ‖weight s z * evenDiff ψ x z‖ ≤ M * cost s z := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg s z), cost,
    mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (hψ.second _ hx _) (weight_nonneg s z)

omit [NeZero n] in
theorem lap_meas (hψ : Measurable ψ) (s : ℝ) : Measurable (lap s ψ) := by
  have hm : Measurable (fun z : R × R => weight s z.2 * evenDiff ψ z.1 z.2) := by
    unfold weight evenDiff
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [NeZero n] in
theorem cut_meas (hψ : Measurable ψ) (s : ℝ) (m : ℕ) :
    Measurable (cut s ψ m) := by
  have hm : Measurable (fun z : R × R => mask m z.2 * row s ψ z.1 z.2) := by
    unfold row weight mask stepSize
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem cut_eq (hs : 0 < s) (h1 : s < 1) (hψ : Bounds Ω ψ M) (x : R) (m : ℕ) :
    2 * cut s ψ m x = ∫ z, mask m z * (weight s z * evenDiff ψ x z) := by
  let F := fun z => mask m z * row s ψ x z
  have hi : Integrable F := by
    refine ((cost_integrable hs h1).const_mul ((m:ℝ)*(2*M))).mono' ?_
      (Eventually.of_forall (masked_row_bound hψ s x m))
    refine (show Measurable F from ?_).aestronglyMeasurable
    have hm := hψ.meas
    unfold F row weight mask stepSize
    fun_prop
  have hi' : Integrable (fun z => F (-z)) :=
    (Measure.measurePreserving_neg _).integrable_comp_of_integrable hi
  change 2 * (∫ z, F z) = _
  rw [two_mul]
  conv_lhs => rhs; rw [← integral_neg_eq_self]
  rw [← integral_add hi hi']
  apply integral_congr_ae
  filter_upwards with z
  simp only [F, row, mask_neg, weight, norm_neg, ← sub_eq_add_neg, evenDiff]
  ring

theorem cut_bound (hs : 0 < s) (h1 : s < 1) (hψ : Bounds Ω ψ M)
    {x : R} (hx : x ∈ Ω) (m : ℕ) :
    ‖2 * cut s ψ m x‖ ≤ ∫ z : R, M * cost s z := by
  rw [cut_eq hs h1 hψ]
  exact norm_integral_le_of_norm_le ((cost_integrable hs h1).const_mul M)
    (Eventually.of_forall fun z => (mask_norm m z _).trans (even_bound hψ s hx z))

theorem lap_bound (hs : 0 < s) (h1 : s < 1) (hψ : Bounds Ω ψ M)
    {x : R} (hx : x ∈ Ω) :
    ‖lap s ψ x‖ ≤ ∫ z : R, M * cost s z := by
  exact norm_integral_le_of_norm_le ((cost_integrable hs h1).const_mul M)
    (Eventually.of_forall <| even_bound hψ s hx)

theorem cut_limit (hs : 0 < s) (h1 : s < 1) (hψ : Bounds Ω ψ M)
    {x : R} (hx : x ∈ Ω) :
    Tendsto (fun m => 2 * cut s ψ m x) atTop (𝓝 (lap s ψ x)) := by
  simp_rw [cut_eq hs h1 hψ]
  unfold lap
  refine tendsto_integral_of_dominated_convergence (fun z => M * cost s z)
    (fun m => ?_) ((cost_integrable hs h1).const_mul M)
    (fun m => Eventually.of_forall fun z => (mask_norm m z _).trans (even_bound hψ s hx z))
    (Eventually.of_forall fun z => mask_limit fun he => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have hm := hψ.meas
    unfold mask weight stepSize evenDiff
    fun_prop
  simp [he,evenDiff,two_mul,add_sub_cancel_right]

end NonLocalLib.Application.F10Cuts

/-!
# F10 · two orientations of the Green identity

The directed terms inside Ω are regularized, and the exterior flux
is absolutely integrable against bounded tests. This does not assume
the weak Green identity or continuity of the load.
-/

namespace NonLocalLib.Application.F10Edges
open MeasureTheory Set Filter Topology NonLocalLib.Application.F5 NonLocalLib.Application.F10Graph
open NonLocalLib.Application.F10Smooth NonLocalLib.Application.F10BoundaryCost NonLocalLib.Application.F10Cuts
open NonLocalLib.Application.F7Charts
open scoped ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)} {s M N : ℝ} {ψ v : Space n → ℝ}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)

def inside (Ω : Set R) (s : ℝ) (ψ v : R → ℝ) (m : ℕ) :=
  (Ω ×ˢ (univ : Set R)).indicator
    (fun z => mask m (z.2-z.1) * row s ψ z.1 (z.2-z.1) * v z.1)

def outside (Ω : Set R) (s : ℝ) (ψ v : R → ℝ) :=
  (Ω ×ˢ Ωᶜ).indicator (fun z => kernel s z * (ψ z.2-ψ z.1) * v z.2)

def flux (Ω : Set R) (s : ℝ) (ψ : R → ℝ) (y : R) :=
  ∫ x in Ω, kernel s (x,y) * (ψ y-ψ x)

def paired (Ω : Set R) (s : ℝ) (ψ v : R → ℝ) (z : R × R) :=
  gradient Ω s ψ z * gradient Ω s v z

def multiplier (m : ℕ) (f : R × R → ℝ) (z : R × R) :=
  mask m (z.2-z.1) * f z

omit [NeZero n] in
theorem mul_integrable {f : R × R → ℝ} (hi : Integrable f ν) (m : ℕ) :
    Integrable (multiplier m f) ν := by
  have hm : Measurable (fun z : R × R => mask m (z.2-z.1)) := by
    unfold mask stepSize
    fun_prop
  exact hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun z => mask_norm m _ _)

omit [NeZero n] in
theorem mul_limit {f : R × R → ℝ} (hi : Integrable f ν) (hd : ∀ x, f (x,x) = 0) :
    Tendsto (fun m => ∫ z, multiplier m f z ∂ν) atTop (𝓝 (∫ z, f z ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun m => (mul_integrable hi m).aestronglyMeasurable) hi.norm
    (fun m => Eventually.of_forall fun z => mask_norm m _ _)
    (Eventually.of_forall fun z => mask_limit fun h => ?_)
  obtain ⟨x,y⟩ := z
  change y-x = 0 at h
  rw [sub_eq_zero.mp h,hd]

theorem inside_integrable (hs : 0 < s) (h1 : s < 1)
    (hb : Bornology.IsBounded Ω) (ho : MeasurableSet Ω)
    (hψ : Bounds Ω ψ M) (hv : Measurable v) (bv : ∀ x, |v x| ≤ N) (m : ℕ) :
    Integrable (inside Ω s ψ v m) ν := by
  have hm : Measurable (inside Ω s ψ v m) := by
    have h := hψ.meas
    refine Measurable.indicator ?_ (ho.prod MeasurableSet.univ)
    unfold row weight mask stepSize
    fun_prop
  refine ((major_integrable hs h1 hb ho).const_mul ((m:ℝ)*(2*M)*N)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with z
  by_cases hz : z ∈ Ω ×ˢ (univ : Set R)
  · simp only [inside, major, indicator_of_mem hz, norm_mul _ (v z.1), Real.norm_eq_abs (v z.1)]
    have h := masked_row_bound hψ s z.1 m (z.2-z.1)
    exact (mul_le_mul h (bv _) (abs_nonneg _) ((norm_nonneg _).trans h)).trans
      (le_of_eq (by ring))
  simp [inside,major,hz]

theorem outside_integrable (hs : 0 < s) (h1 : s < 1)
    (hb : Bornology.IsBounded Ω) (hΩ : LipschitzBoundary Ω)
    (hψ : Bounds Ω ψ M) (hv : Measurable v) (bv : ∀ x, |v x| ≤ N) :
    Integrable (outside Ω s ψ v) ν := by
  have ho := hΩ.1.measurableSet
  have hm : Measurable (outside Ω s ψ v) := by
    have h := hψ.meas
    refine Measurable.indicator ?_ (ho.prod ho.compl)
    unfold kernel
    fun_prop
  refine ((crossing_integrable hs h1 hb hΩ).const_mul (M*N)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with z
  by_cases hz : z ∈ Ω ×ˢ Ωᶜ
  · simp only [outside, F10BoundaryCost.crossing, indicator_of_mem hz, Real.norm_eq_abs, abs_mul,
      kernel_eq, abs_of_nonneg (weight_nonneg _ _),abs_sub_comm (ψ z.2)]
    have h := hψ.first z.1 hz.1 (z.2-z.1)
    rw [add_shift] at h
    have hu := mul_le_mul_of_nonneg_left h (weight_nonneg s (z.2-z.1))
    exact (mul_le_mul hu (bv _) (abs_nonneg _)
      ((mul_nonneg (weight_nonneg _ _) (abs_nonneg _)).trans hu)).trans (le_of_eq (by ring))
  simp [outside,F10BoundaryCost.crossing,hz]

omit [NeZero n] in
theorem inside_eq (ho : MeasurableSet Ω) {m : ℕ} (hi : Integrable (inside Ω s ψ v m) ν) :
    (∫ z, inside Ω s ψ v m z ∂ν) = ∫ x in Ω, cut s ψ m x * v x := by
  rw [integral_prod _ hi, ← integral_indicator ho]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx, ← integral_add_left_eq_self (μ := (volume : Measure R))
      (fun y => inside Ω s ψ v m (x,y)) x, cut, ← integral_mul_const]
    simp [inside,hx]
  simp [inside,hx]

omit [NeZero n] in
theorem outside_eq (ho : MeasurableSet Ω) (hi : Integrable (outside Ω s ψ v) ν) :
    (∫ z, outside Ω s ψ v z ∂ν) = ∫ y in Ωᶜ, flux Ω s ψ y * v y := by
  rw [integral_prod_symm _ hi, ← integral_indicator ho.compl]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ωᶜ
  · rw [indicator_of_mem hy, flux, ← integral_mul_const, ← integral_indicator ho]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · rw [outside,indicator_of_mem (show (x,y) ∈ Ω ×ˢ Ωᶜ from ⟨hx,hy⟩),indicator_of_mem hx]
    rw [outside,indicator_of_notMem (show (x,y) ∉ Ω ×ˢ Ωᶜ from fun h => hx h.1),
      indicator_of_notMem hx]
  simp [outside,show y ∈ Ω from not_not.mp hy]

omit [NeZero n] in
theorem combine (m : ℕ) (Ω : Set R) (s : ℝ) (ψ v : R → ℝ) (z : R × R) :
    multiplier m (paired Ω s ψ v) z =
      (inside Ω s ψ v m z + inside Ω s ψ v m z.swap) +
      (multiplier m (outside Ω s ψ v) z + multiplier m (outside Ω s ψ v) z.swap) := by
  have h : mask m (z.1-z.2) = mask m (z.2-z.1) := by
    rw [← neg_sub z.2 z.1, mask_neg]
  have h' : weight s (z.1-z.2) = weight s (z.2-z.1) := by
    rw [weight, weight, norm_sub_rev]
  have hs : Real.sqrt (weight s (z.2-z.1)) ^ 2 = weight s (z.2-z.1) :=
    Real.sq_sqrt (weight_nonneg _ _)
  by_cases hx : z.1 ∈ Ω <;> by_cases hy : z.2 ∈ Ω <;>
    simp only [multiplier, paired, gradient, rate, incident, inside, outside,
      indicator, mem_prod, mem_ofPred_eq, mem_univ, mem_compl_iff, Prod.fst_swap, Prod.snd_swap,
      hx,hy,kernel_eq,h,h',row,add_shift] <;> simp only [or_true,true_or,false_or,
      and_true,and_false,not_false_eq_true,not_true_eq_false,ite_true,ite_false] <;>
    first | ring1 | linear_combination (norm := ring) mask m (z.2-z.1) * (ψ z.1 - ψ z.2) * (v z.1 - v z.2) * hs

end NonLocalLib.Application.F10Edges

/-!
# F10 · Green formula on bounded finite-energy test functions
-/

namespace NonLocalLib.Application.F10Green
open MeasureTheory Set Filter Topology NonLocalLib.Application.F5 NonLocalLib.Application.F10Graph
open NonLocalLib.Application.F10Smooth NonLocalLib.Application.F10BoundaryCost NonLocalLib.Application.F10Cuts
open NonLocalLib.Application.F10Poincare NonLocalLib.Application.F10Edges NonLocalLib.Application.F7Charts
open scoped ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)} {s M N : ℝ} {ψ v : Space n → ℝ}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)

theorem inside_limit (hs : 0 < s) (h1 : s < 1) (hb : Bornology.IsBounded Ω)
    (ho : MeasurableSet Ω) (hψ : Bounds Ω ψ M) (hv : Measurable v) (bv : ∀ x, |v x| ≤ N) :
    Tendsto (fun m => 2 * (∫ z, inside Ω s ψ v m z ∂ν)) atTop
      (𝓝 (∫ x in Ω, lap s ψ x * v x)) := by
  have hi := inside_integrable hs h1 hb ho hψ hv bv
  have eq (m : ℕ) : 2 * (∫ z, inside Ω s ψ v m z ∂ν) =
      ∫ x in Ω, (2 * cut s ψ m x) * v x := by
    rw [inside_eq ho (hi m), ← integral_const_mul]
    simp only [mul_assoc]
  simp_rw [eq]
  let K := ∫ z : R, M * cost s z
  refine tendsto_integral_of_dominated_convergence (fun _ => K*N)
    (fun m => ((measurable_const.mul (cut_meas hψ.meas s m)).mul hv).aestronglyMeasurable)
    (integrableOn_const hb.measure_lt_top.ne)
    (fun m => ?_) ?_
  · filter_upwards [ae_restrict_mem ho] with x hx
    rw [norm_mul]
    have u := cut_bound hs h1 hψ hx m
    exact mul_le_mul u (by simpa using bv x) (norm_nonneg _) ((norm_nonneg _).trans u)
  filter_upwards [ae_restrict_mem ho] with x hx
  exact (cut_limit hs h1 hψ hx).mul_const _

omit [NeZero n] in
theorem decomposition {m : ℕ} (hi : Integrable (inside Ω s ψ v m) ν)
    (he : Integrable (outside Ω s ψ v) ν) :
    (∫ z, multiplier m (paired Ω s ψ v) z ∂ν) =
      2 * (∫ z, inside Ω s ψ v m z ∂ν) +
      2 * (∫ z, multiplier m (outside Ω s ψ v) z ∂ν) := by
  have hc := mul_integrable he m
  simp_rw [combine]
  have hi₀ : Integrable (fun z => inside Ω s ψ v m z + inside Ω s ψ v m z.swap) ν := hi.add hi.swap
  have hc₀ : Integrable (fun z => multiplier m (outside Ω s ψ v) z +
      multiplier m (outside Ω s ψ v) z.swap) ν := hc.add hc.swap
  rw [integral_add hi₀ hc₀, integral_add hi (show Integrable (fun z => inside Ω s ψ v m z.swap) ν from hi.swap),
    integral_add hc (show Integrable (fun z => multiplier m (outside Ω s ψ v) z.swap) ν from hc.swap), integral_prod_swap, integral_prod_swap, two_mul, two_mul]

theorem bounded (hs : 0 < s) (h1 : s < 1) (hb : Bornology.IsBounded Ω)
    (hΩ : LipschitzBoundary Ω) (hψ : Bounds Ω ψ M) (hv : admissible Ω s v)
    (bv : ∀ x, |v x| ≤ N) :
    (∫ z, paired Ω s ψ v z ∂ν) = (∫ x in Ω, lap s ψ x * v x) +
      2 * (∫ y in Ωᶜ, flux Ω s ψ y * v y) := by
  have ho := hΩ.1.measurableSet
  have hi := inside_integrable hs h1 hb ho hψ hv.1 bv
  have he := outside_integrable hs h1 hb hΩ hψ hv.1 bv
  have hp : Integrable (paired Ω s ψ v) ν :=
    (admissible_smooth hs h1 hb ho hψ).2.2.integrable_mul hv.2.2
  have hP := mul_limit hp (fun x => by simp [paired,gradient])
  have hE := mul_limit he (fun x => by simp [outside,indicator])
  have hI := inside_limit hs h1 hb ho hψ hv.1 bv
  rw [← outside_eq ho he]
  exact tendsto_nhds_unique hP ((hI.add (hE.const_mul 2)).congr'
    (Eventually.of_forall fun m => (decomposition (hi m) he).symm))

theorem lap_mem (hs : 0 < s) (h1 : s < 1) (hb : Bornology.IsBounded Ω)
    (ho : MeasurableSet Ω) (hψ : Bounds Ω ψ M) :
    MemLp (lap s ψ) 2 (volume.restrict Ω) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine (memLp_const (∫ z : R, M * cost s z)).mono
    (lap_meas hψ.meas s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem ho] with x hx
  exact (lap_bound hs h1 hψ hx).trans (le_abs_self _)

end NonLocalLib.Application.F10Green
