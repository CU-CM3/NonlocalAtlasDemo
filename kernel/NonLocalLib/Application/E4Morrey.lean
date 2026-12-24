module

public import NonLocalLib.Application.E4Scales
public import NonLocalLib.Kernel.Campanato
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A global Morrey estimate by commuting averages

Brasco, Lindgren and Schikorra, CVGMT revision 3 (2018), definition
on PDF p. 7 and Theorem 2.8 on PDF pp. 11–12. Use full-space ball
averages. Hölder's inequality controls their translations. Fubini
commutes two radii, so a change of scale costs at most two translation
errors. The resulting dyadic limits agree with the original function
almost everywhere. No estimate for the volume of intersected balls
and no prior Hölder or Campanato bound are assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4Morrey
open MeasureTheory Real Set Filter Topology Metric NonLocalLib.Kernel Campanato
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ}
    {r s A B α β q D : ℝ}

def size (μ : Measure E) (q : ℝ) (f : E → ℝ) := (eLpNorm f (ENNReal.ofReal q) μ).toReal

def V (μ : Measure E) (r : ℝ) := μ.real (closedBall (0 : E) r)

def avg (μ : Measure E) (f : E → ℝ) (r : ℝ) (x : E) :=
  (V μ r)⁻¹ * ∫ z in closedBall 0 r, f (x + z) ∂μ

omit [BorelSpace E] in
theorem vol_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) : 0 < V μ r :=
  ENNReal.toReal_pos (ne_of_gt ((measure_ball_pos μ 0 hr).trans_le
    (measure_mono ball_subset_closedBall))) measure_closedBall_lt_top.ne

theorem vol_scale (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    V μ r = r ^ (Module.finrank ℝ E : ℝ) * V μ 1 := by
  rw [rpow_natCast]
  exact μ.addHaar_real_closedBall' 0 hr.le

theorem exponent_one (hq : 1 ≤ q) : 1 ≤ ENNReal.ofReal q := by
  exact ENNReal.one_le_ofReal.mpr hq

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem size_shift (hq : MemLp f (ENNReal.ofReal q) μ) (x : E) :
    size μ q (fun t => f (x + t)) = size μ q f := by
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (p := ENNReal.ofReal q)
    hq.aestronglyMeasurable (measurePreserving_add_left μ x))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shifted (hf : MemLp f (ENNReal.ofReal q) μ) (x : E) :
    MemLp (fun t => f (x + t)) (ENNReal.ofReal q) μ :=
  hf.comp_measurePreserving (measurePreserving_add_left μ x)

theorem local_int (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) μ) (x : E) (r : ℝ) :
    IntegrableOn (fun z => f (x + z)) (closedBall 0 r) μ :=
  ((shifted hf x).locallyIntegrable (exponent_one hq)).integrableOn_isCompact
    (isCompact_closedBall _ _)

omit [BorelSpace E] in
/-- A local L¹ bound from the global Lq norm. -/
theorem local_size (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) μ) (r : ℝ) :
    (∫ z in closedBall 0 r, ‖f z‖ ∂μ) ≤ size μ q f * V μ r ^ (1 - 1 / q) := by
  have hq' := zero_lt_one.trans_le hq
  let ν := μ.restrict (closedBall 0 r)
  have hs : AEStronglyMeasurable f ν := hf.aestronglyMeasurable.restrict
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (exponent_one hq) hs
  rw [ENNReal.toReal_one,div_one,ENNReal.toReal_ofReal hq'.le,
    Measure.restrict_apply_univ] at hb
  have hv : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hq').mpr hq)
  have ht : (μ (closedBall 0 r)) ^ (1 - 1/q) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hv measure_closedBall_lt_top.ne
  rw [integral_norm_eq_lintegral_eNorm hs,← eLpNorm_one_eq_lintegral_eNorm hs, size,
    V,Measure.real_def,ENNReal.toReal_rpow,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top ht)
  exact hb.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure f Measure.restrict_le_self) bot_le)

/-- A uniform first-difference bound, equivalently any upper bound A
on the Nikol'skii seminorm on p. 7. -/
def First (μ : Measure E) (f : E → ℝ) (q β A : ℝ) : Prop :=
  ∀ h : E, h ≠ 0 → size μ q (fun z => f (h + z) - f z) ≤ A * ‖h‖ ^ β

def theta (N q α β : ℝ) := (α*q + N) / (β*q)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem plain_size (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) μ) (x : E) :
    size μ q (fun z => f (x + z) - f z) ≤ 2 * size μ q f := by
  rw [two_mul]
  calc
    _ ≤ size μ q (fun z => f (x + z)) + size μ q f := by
      unfold size
      rw [← ENNReal.toReal_add (shifted hf x).eLpNorm_ne_top hf.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(shifted hf x).eLpNorm_ne_top,hf.eLpNorm_ne_top⟩)
        (eLpNorm_sub_le (f := fun z => f (x + z)) (g := f) (exponent_one hq))
    _ = _ := by rw [size_shift hf]

omit [FiniteDimensional ℝ E] in
theorem shift_size (hN : 0 < (Module.finrank ℝ E : ℝ)) (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (hA : 0 ≤ A) (h : First μ f q β A)
    (ha : 0 < α) (hg : α < β - (Module.finrank ℝ E : ℝ)/q)
    {x y : E} (hr : 0 < r) (hxy : dist x y ≤ r) :
    let N := (Module.finrank ℝ E : ℝ)
    let θ := theta N q α β
    size μ q (fun z => f (x + z) - f (y + z)) ≤
      A ^ θ * (2 * size μ q f) ^ (1 - θ) * r ^ (α + N/q) := by
  intro N θ
  have hq' := zero_lt_one.trans_le hq
  have hb : 0 < β := by linarith [div_pos hN hq']
  let g := fun z => f ((x - y) + z) - f z
  have hg' : MemLp g (ENNReal.ofReal q) μ := (shifted hf (x-y)).sub hf
  have he : (fun z => f (x+z) - f (y+z)) = (fun z => g (y+z)) := by
    funext z
    simp [g,← add_assoc]
  rw [he, size_shift hg' y]
  have hb' : 0 ≤ size μ q f := ENNReal.toReal_nonneg
  by_cases hx : x = y
  · subst y
    simp only [g,sub_self,zero_add]
    have hz : size μ q (fun _ : E => (0 : ℝ)) = 0 := by simp [size]
    rw [hz]
    positivity
  refine E4Scales.interpolation ENNReal.toReal_nonneg hA (by positivity) hN hq' ha hg hr ?_
    (plain_size hq hf _)
  rw [dist_eq_norm] at hxy
  exact (h _ (sub_ne_zero.mpr hx)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) hxy hb.le) hA)

/-- Convert the normalized L¹ estimate to an estimate on a translation
of one average. -/
theorem avg_diff (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) μ)
    (hs : 0 < s) (x y : E) :
    dist (avg μ f s x) (avg μ f s y) ≤
      size μ q (fun z => f (x + z) - f (y + z)) * V μ s ^ (-(1 / q)) := by
  let g := fun z => f (x+z) - f (y+z)
  have vg := vol_pos μ hs
  have hg : MemLp g (ENNReal.ofReal q) μ := (shifted hf x).sub (shifted hf y)
  rw [avg,avg,dist_eq_norm,← mul_sub,← integral_sub (local_int hq hf x s)
    (local_int hq hf y s),norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vg)]
  have hh := (norm_integral_le_integral_norm (μ := μ.restrict (closedBall 0 s)) g).trans
    (local_size hq hg s)
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr vg.le)).trans_eq ?_
  rw [sub_eq_add_neg,Real.rpow_add vg,Real.rpow_one]
  change _ = size μ q g * _
  field_simp

theorem volume_factor (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r)
    (hs : r / 2 ≤ s) (hq : 1 ≤ q) :
    V μ s ^ (-(1/q)) ≤ r ^ (-((Module.finrank ℝ E : ℝ)/q)) * V μ (1/2) ^ (-(1/q)) := by
  have hq' := zero_lt_one.trans_le hq
  have hv : V μ (r/2) ≤ V μ s :=
    measureReal_mono (closedBall_subset_closedBall hs) measure_closedBall_lt_top.ne
  refine (Real.rpow_le_rpow_of_nonpos (vol_pos μ (half_pos hr)) hv (neg_nonpos.mpr (div_nonneg zero_le_one hq'.le))).trans_eq ?_
  have he : V μ (r/2) = r ^ (Module.finrank ℝ E : ℝ) * V μ (1/2) := by
    rw [vol_scale μ (half_pos hr),vol_scale μ (by norm_num : (0:ℝ) < 1/2),
      show r/2 = r * (1/2) by ring,Real.mul_rpow hr.le (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc]
  rw [he,Real.mul_rpow (rpow_nonneg hr.le _) (vol_pos μ (by norm_num : (0:ℝ) < 1/2)).le,
    ← Real.rpow_mul hr.le]
  congr 2
  ring

def modulus (μ : Measure E) (N q α β A B : ℝ) :=
  A ^ theta N q α β * (2 * B) ^ (1 - theta N q α β) * V μ (1/2) ^ (-(1/q))

theorem horizontal (hN : 0 < (Module.finrank ℝ E : ℝ)) (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (hA : 0 ≤ A) (h : First μ f q β A)
    (ha : 0 < α) (hg : α < β - (Module.finrank ℝ E : ℝ)/q)
    {x y : E} (hr : 0 < r) (hs : r / 2 ≤ s) (hxy : dist x y ≤ r) :
    dist (avg μ f s x) (avg μ f s y) ≤
      modulus μ (Module.finrank ℝ E : ℝ) q α β A (size μ q f) * r ^ α := by
  have hb : 0 ≤ size μ q f := ENNReal.toReal_nonneg
  have hv := vol_pos μ ((half_pos hr).trans_le hs)
  have hm := shift_size hN hq hf hA h ha hg hr hxy
  refine (avg_diff hq hf ((half_pos hr).trans_le hs) x y).trans ?_
  refine (mul_le_mul hm (volume_factor μ hr hs hq) (rpow_nonneg hv.le _) (by positivity)).trans_eq ?_
  unfold modulus
  rw [rpow_add hr,rpow_neg hr.le]
  field_simp

/-- Fubini is applicable even for an Lq function of noncompact support. -/
theorem double_int (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) μ) (mf : Measurable f)
    (x : E) (r s : ℝ) :
    Integrable (Function.uncurry (fun y z => f (x + y + z)))
      ((μ.restrict (closedBall 0 r)).prod (μ.restrict (closedBall 0 s))) := by
  have hm : StronglyMeasurable (Function.uncurry (fun y z => f (x + y + z))) :=
    (mf.comp ((measurable_const.add measurable_fst).add measurable_snd)).stronglyMeasurable
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun y => local_int hq hf (x+y) s), ?_⟩
  have hc : IntegrableOn (fun _ : E => size μ q f * V μ s ^ (1-1/q)) (closedBall 0 r) μ :=
    integrableOn_const measure_closedBall_lt_top.ne
  apply hc.mono' (hm.norm.integral_prod_right').aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hb := local_size hq (shifted hf (x+y)) s
  rw [size_shift hf] at hb
  exact hb

theorem inner_int (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) μ) (mf : Measurable f)
    (x : E) (r s : ℝ) :
    IntegrableOn (fun z => avg μ f r (x+z)) (closedBall 0 s) μ :=
  (double_int hq hf mf x s r).integral_prod_left.const_mul _

theorem commute (hq : 1 ≤ q) (hf : MemLp f (ENNReal.ofReal q) μ) (mf : Measurable f)
    (x : E) (r s : ℝ) :
    avg μ (avg μ f r) s x = avg μ (avg μ f s) r x := by
  unfold avg
  rw [integral_const_mul,integral_const_mul,
    integral_integral_swap (double_int hq hf mf x s r),mul_left_comm]
  congr 2
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with z
  rw [add_right_comm x z y]

theorem compare_avg {g : E → ℝ} {x : E} {c : ℝ} (hr : 0 < r)
    (hg : IntegrableOn (fun z => g (x+z)) (closedBall 0 r) μ)
    (h : ∀ z ∈ closedBall (0 : E) r, dist c (g (x+z)) ≤ D) :
    dist c (avg μ g r x) ≤ D := by
  have hv := vol_pos μ hr
  have hc : IntegrableOn (fun _ : E => c) (closedBall 0 r) μ :=
    integrableOn_const measure_closedBall_lt_top.ne
  have he : c - avg μ g r x =
      (V μ r)⁻¹ * ∫ z in closedBall 0 r, c - g (x+z) ∂μ := by
    rw [integral_sub hc hg,setIntegral_const,smul_eq_mul,avg,mul_sub,← mul_assoc]
    change c - _ = (V μ r)⁻¹ * V μ r * c - _
    rw [inv_mul_cancel₀ hv.ne',one_mul]
  rw [dist_eq_norm,he,norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv)]
  calc
    _ ≤ (V μ r)⁻¹ * ∫ z in closedBall 0 r, ‖c - g (x+z)‖ ∂μ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_pos.mpr hv).le
    _ ≤ (V μ r)⁻¹ * ∫ _z in closedBall (0 : E) r, D ∂μ := by
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hv).le
      refine setIntegral_mono_on (hc.sub hg).norm (integrableOn_const measure_closedBall_lt_top.ne)
        measurableSet_closedBall ?_
      intro z hz
      exact (dist_eq_norm c (g (x+z))) ▸ h z hz
    _ = D := by
      rw [setIntegral_const,smul_eq_mul]
      exact inv_mul_cancel_left₀ hv.ne' D

theorem step (hN : 0 < (Module.finrank ℝ E : ℝ)) (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (mf : Measurable f)
    (hA : 0 ≤ A) (h : First μ f q β A) (ha : 0 < α) (hg : α < β - (Module.finrank ℝ E : ℝ)/q)
    {x y : E} (hr : 0 < r) (hxy : dist x y ≤ r / 2) :
    dist (avg μ f r x) (avg μ f (r/2) y) ≤
      (2 * modulus μ (Module.finrank ℝ E : ℝ) q α β A (size μ q f)) * r ^ α := by
  rw [mul_assoc,two_mul]
  refine (dist_triangle _ (avg μ (avg μ f r) (r/2) y) _).trans (add_le_add ?_ ?_)
  · apply compare_avg (half_pos hr) (inner_int hq hf mf _ _ _)
    intro z hz
    apply horizontal hN hq hf hA h ha hg hr (half_le_self hr.le)
    rw [mem_closedBall,dist_zero_right] at hz
    refine (dist_triangle _ y _).trans ?_
    rw [dist_comm y (y+z),dist_eq_norm (y+z) y,add_sub_cancel_left]
    linarith only [hxy,hz]
  · rw [commute hq hf mf,dist_comm]
    apply compare_avg hr (inner_int hq hf mf _ _ _)
    intro z hz
    apply horizontal hN hq hf hA h ha hg hr le_rfl
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    simpa [mem_closedBall] using hz

theorem as_average (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (hr : 0 < r) (f : E → ℝ) :
    avg μ f r x = ⨍ z in closedBall x r, f z ∂μ := by
  have hp := (measurePreserving_add_left μ x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding f (closedBall x r)
  have hs : (fun z => x+z) ⁻¹' closedBall x r = closedBall (0 : E) r := by
    ext z
    simp [mem_closedBall,dist_eq_norm]
  rw [hs] at hp
  rw [avg,hp,setAverage_eq,smul_eq_mul,V,μ.addHaar_real_closedBall' 0 hr.le,
    μ.addHaar_real_closedBall' x hr.le]

theorem continuous_of_local {Z : Type*} [MetricSpace Z] {v : Z → ℝ}
    {C R : ℝ} (ha : 0 < α) (hr : 0 < R)
    (h : ∀ x y, dist x y ≤ R → dist (v x) (v y) ≤ C * dist x y ^ α) : Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun y => C * dist y x ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp
      (continuous_id'.dist continuous_const))
  refine squeeze_zero' (g := fun y => C * dist y x ^ α) (Eventually.of_forall (fun _ => dist_nonneg)) ?_ ?_
  · filter_upwards [ball_mem_nhds x hr] with y hy
    exact h y x (le_of_lt (mem_ball.mp hy))
  · simpa only [dist_self,Real.zero_rpow ha.ne',mul_zero] using hc.tendsto x

theorem local_rep (hN : 0 < (Module.finrank ℝ E : ℝ)) (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (mf : Measurable f)
    (hA : 0 ≤ A) (h : First μ f q β A) (ha : 0 < α) (hg : α < β - (Module.finrank ℝ E : ℝ)/q)
    {R : ℝ} (hR : 0 < R) :
    ∃ v : E → ℝ, v =ᵐ[μ] f ∧ Continuous v ∧ ∀ x y, dist x y ≤ R/2 →
      dist (v x) (v y) ≤
        factor (2 * modulus μ (Module.finrank ℝ E : ℝ) q α β A (size μ q f)) α * dist x y ^ α := by
  let D := 2 * modulus μ (Module.finrank ℝ E : ℝ) q α β A (size μ q f)
  have hD : 0 ≤ D := by
    have hb : 0 ≤ size μ q f := ENNReal.toReal_nonneg
    have hv := vol_pos μ (by norm_num : (0 : ℝ) < 1/2)
    unfold D modulus
    positivity
  obtain ⟨v,lim,est⟩ := dyadic hR ha hD (fun x n => avg μ f (radius R n) x) (by
    intro x y n hxy
    rw [half]
    exact step hN hq hf mf hA h ha hg (positive hR n) hxy)
  refine ⟨v,?_,continuous_of_local ha (half_pos hR) est,est⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ
    (hf.locallyIntegrable (exponent_one hq)) 1] with x hx
  have ht := hx (fun _ : ℕ => x) (radius R) (vanishes hR) (by
    filter_upwards with n
    rw [one_mul]
    exact mem_closedBall_self (positive hR n).le)
  exact tendsto_nhds_unique (lim x) (ht.congr' (Eventually.of_forall
    (fun n => (as_average μ x (positive hR n) f).symm)))

def K (μ : Measure E) (N q α β : ℝ) :=
  factor (2 * (2 : ℝ) ^ (1 - theta N q α β) * V μ (1/2) ^ (-(1/q))) α

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem factor_split (μ : Measure E) (N : ℝ) (hB : 0 ≤ B) :
    factor (2 * modulus μ N q α β A B) α =
      K μ N q α β * A ^ theta N q α β * B ^ (1 - theta N q α β) := by
  unfold K modulus factor
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hB]
  ring

theorem global_rep (hN : 0 < (Module.finrank ℝ E : ℝ)) (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (mf : Measurable f)
    (hA : 0 ≤ A) (h : First μ f q β A) (ha : 0 < α) (hg : α < β - (Module.finrank ℝ E : ℝ)/q) :
    let N := (Module.finrank ℝ E : ℝ)
    let θ := theta N q α β
    ∃ v : E → ℝ, v =ᵐ[μ] f ∧ Continuous v ∧ ∀ x y, dist (v x) (v y) ≤
      K μ N q α β * A ^ θ * size μ q f ^ (1 - θ) * dist x y ^ α := by
  intro N θ
  obtain ⟨v,hv,cv,_⟩ := local_rep hN hq hf mf hA h ha hg zero_lt_one
  refine ⟨v,hv,cv,?_⟩
  intro x y
  obtain ⟨w,hw,cw,est⟩ := local_rep hN hq hf mf hA h ha hg
    (show 0 < 2 * (dist x y + 1) by positivity)
  have he := (Continuous.ae_eq_iff_eq μ cv cw).mp (hv.trans hw.symm)
  have h₁ := est x y (by linarith)
  rw [factor_split _ _ (show 0 ≤ size μ q f from ENNReal.toReal_nonneg),← he] at h₁
  exact h₁

/-- Include zero to avoid a separate nonemptiness convention. -/
def slopes (μ : Measure E) (f : E → ℝ) (q β : ℝ) : Set ℝ :=
  insert 0 {c : ℝ | ∃ h : E, h ≠ 0 ∧ c =
    size μ q (fun z => f (h + z) - f z) / ‖h‖ ^ β}

def seminorm (μ : Measure E) (f : E → ℝ) (q β : ℝ) := sSup (slopes μ f q β)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem first_bound (hb : BddAbove (slopes μ f q β)) :
    0 ≤ seminorm μ f q β ∧ First μ f q β (seminorm μ f q β) := by
  refine ⟨le_csSup hb (mem_insert _ _), ?_⟩
  intro h hh
  apply (div_le_iff₀ (rpow_pos_of_pos (norm_pos_iff.mpr hh) _)).mp
  exact le_csSup hb (mem_insert_of_mem _ ⟨h,hh,rfl⟩)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem first_ae {g : E → ℝ} (he : f =ᵐ[μ] g) (h : First μ f q β A) : First μ g q β A := by
  intro y hy
  have hd : (fun z => f (y+z) - f z) =ᵐ[μ] fun z => g (y+z) - g z := by
    filter_upwards [he,(measurePreserving_add_left μ y).quasiMeasurePreserving.ae he] with z hz hz'
    exact congrArg₂ (· - ·) hz' hz
  rw [size,← eLpNorm_congr_ae hd]
  exact h y hy

omit [BorelSpace E] in
theorem K_pos (μ : Measure E) [μ.IsAddHaarMeasure] (N q β : ℝ) (ha : 0 < α) :
    0 < K μ N q α β := by
  have hv := vol_pos μ (by norm_num : (0:ℝ) < 1/2)
  have hr : 0 < 1 - ratio α := sub_pos.mpr (rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) ha)
  unfold K factor
  positivity

-- claim: E4-t2-8@1
/-- Global Hölder bound of Theorem 2.8, in the usual representative
sense for Lq. The constant K depends on the fixed Haar normalization,
dimension and exponents only. The norm and first-difference seminorm
are actual quantities computed from f. -/
theorem morrey (hN : 0 < (Module.finrank ℝ E : ℝ)) (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (hb : BddAbove (slopes μ f q β))
    (ha : 0 < α) (hg : α < β - (Module.finrank ℝ E : ℝ)/q) :
    let N := (Module.finrank ℝ E : ℝ)
    let θ := (α * q + N) / (β * q)
    0 < K μ N q α β ∧
    ∃ v : E → ℝ, v =ᵐ[μ] f ∧ Continuous v ∧
      ∀ x y, dist (v x) (v y) ≤ K μ N q α β *
        (seminorm μ f q β) ^ θ * (size μ q f) ^ (1 - θ) * dist x y ^ α := by
  intro N θ
  obtain ⟨hA,h⟩ := first_bound hb
  have he := hf.aestronglyMeasurable.ae_eq_mk
  obtain ⟨v,hv,cv,ev⟩ := global_rep hN hq (hf.ae_eq he) hf.aestronglyMeasurable.measurable_mk
    hA (first_ae he h) ha hg
  refine ⟨K_pos _ _ _ _ ha, v, hv.trans he.symm, cv, ?_⟩
  intro x y
  rw [size,eLpNorm_congr_ae he]
  exact ev x y

#print axioms morrey

end NonLocalLib.Application.E4Morrey
