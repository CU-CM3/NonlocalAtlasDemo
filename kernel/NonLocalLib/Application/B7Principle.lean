module

public import NonLocalLib.Application.B7Graph
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

/-!
# B7 · The weak equation gives level-energy control

Symmetrize the antisymmetric term by averaging its two orientations.
The positive-part test belongs to the closed energy graph, with no
integrability assumption on the untruncated kernel near the diagonal.
-/

namespace NonLocalLib.Application.B7Testing
open MeasureTheory Set Filter Topology NonLocalLib.Application.B7Levels NonLocalLib.Application.B7Cancellation
open NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison NonLocalLib.Application.C7Forms NonLocalLib.Application.B7Graph
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k a : E × E → ℝ} {α c D q t : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)

def excess (k a : E × E → ℝ) (q t : ℝ) (u : E → ℝ) (z : E × E) :=
  B7Pair.error (a z) (k z) q t (u z.1) (u z.2)

def paired (k a : E × E → ℝ) (u v : E → ℝ) (z : E × E) :=
  (1/2:ℝ)*(k z * (u z.1-u z.2)*(v z.1-v z.2)+a z*(u z.1-u z.2)*(v z.1+v z.2))

omit [Nontrivial E] in
theorem fractional_congr {f g : E → ℝ} (α : ℝ) (he : f =ᵐ[volume] g) :
    fractional α f volume = fractional α g volume := by
  refine lintegral_congr_ae ?_
  filter_upwards [he] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [he] with y hy
  rw [density,density,hx,hy]

variable (h : Bounds Ω k a α c D q)

include h

omit [Nontrivial E] in
theorem measurable_excess {u : E → ℝ} (hu : Measurable u) (t : ℝ) :
    Measurable (excess k a q t u) := by
  have hm := h.meas_k
  have ha := h.ma
  unfold excess B7Pair.error
  refine Measurable.ite (measurableSet_eq_fun (hu.comp measurable_fst)
    (hu.comp measurable_snd)) measurable_const ?_
  fun_prop

omit [Nontrivial E] in
theorem pairing (u v : (model Ω k a).space) :
    let f := ⇑((model Ω k a).state u)
    let g := ⇑((model Ω k a).state v)
    Integrable (paired k a f g) ν ∧
      (∫ z, paired k a f g z ∂ν) = form h.comparison u v := by
  intro f g
  let d := model Ω k a
  let F := elastic d f g
  let G := skew d f g
  have hF : Integrable F ν :=
    (L2.integrable_inner (𝕜 := ℝ) (d.field u) (d.field v)).congr (elastic_eq h.nonneg u v)
  have hG : Integrable G ν :=
    (L2.integrable_inner (𝕜 := ℝ) (line h.comparison u)
      (projection h.comparison (d.state v))).congr (skew_eq h.comparison u v)
  have hG' : Integrable (fun z => G z.swap) ν := hG.swap
  have he : paired k a f g = fun z => (1/2:ℝ)*(F z + (G z + G z.swap)) := by
    funext z
    have hs : skew d f g z.swap = a z * (f z.1-f z.2) * g z.2 := by
      simp only [skew,d,model,increment]
      simp only [scalar, h.skew, Prod.fst_swap, Prod.snd_swap, Real.inner_apply,mul_one]
      ring
    unfold G F
    rw [hs]
    simp only [paired,elastic,skew,d,model,increment]
    simp [scalar]
    ring
  rw [he]
  refine ⟨(hF.add (hG.add hG')).const_mul _,?_⟩
  have hT : Integrable (fun z => G z + G z.swap) ν := hG.add hG'
  rw [integral_const_mul,integral_add hF hT,integral_add hG hG',
    integral_prod_swap, variational h.comparison h.nonneg]
  change (1/2:ℝ) * ((∫ z, F z ∂ν) + ((∫ z, G z ∂ν)+(∫ z,G z ∂ν))) =
    (1/2:ℝ)*(∫ z, F z ∂ν)+(∫ z,G z ∂ν)
  ring

omit [Nontrivial E] in
theorem level_estimate (u : (model Ω k a).space)
    (weak : ∀ v, form h.comparison u v ≤ 0) (ht : 0 ≤ t)
    (hi : Integrable (excess k a q t ((model Ω k a).state u)) ν) :
    ENNReal.ofReal (q*c) * fractional α (clip ((model Ω k a).state u) t) volume ≤
      ENNReal.ofReal (∫ z, excess k a q t ((model Ω k a).state u) z ∂ν) := by
  let d := model Ω k a
  obtain ⟨v,hv⟩ := h.truncation u ht
  let f := ⇑(d.state u)
  let g := ⇑(d.state v)
  have hP := pairing h u v
  have h₁ : q * ‖d.field v‖^2 ≤ ∫ z, excess k a q t f z ∂ν := by
    rw [norm_mass,mass,← integral_const_mul]
    refine le_trans (b := ∫ z, paired k a f g z + excess k a q t f z ∂ν) ?_ ?_
    · refine integral_mono_ae ((integrable_sq (d.field v)).const_mul q) (hP.1.add hi) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
        Measure.quasiMeasurePreserving_snd.ae hv, d.field_eq v,h.bound] with z hx hy he hb
      have hg₁ : g z.1 = clip f t z.1 := hx
      have hg₂ : g z.2 = clip f t z.2 := hy
      have he' : d.field v z = Real.sqrt (k z)*(g z.1-g z.2) := by
        rw [he,Data.grad]
        exact congrArg _ (increment Ω k a k g z)
      simp only [paired,he',mul_pow,Real.sq_sqrt (h.nonneg _),hg₁,hg₂,excess]
      rw [← mul_assoc]
      exact B7Pair.estimate h.strict (h.nonneg z) hb t (f z.1) (f z.2)
    rw [integral_add hP.1 hi,hP.2]
    exact add_le_of_nonpos_left (weak _)
  rw [← fractional_congr α hv, ENNReal.ofReal_mul h.strict.le,mul_assoc]
  refine (mul_le_mul_right (h.fractional_bound v) _).trans ?_
  rw [← ENNReal.ofReal_mul h.strict.le]
  exact ENNReal.ofReal_le_ofReal h₁

end NonLocalLib.Application.B7Testing

/-!
# B7 · Vanishing error on pairs of distinct upper levels

The row ratio controls the integrated error by the L² mass.
Near a finite essential supremum the only surviving pairs have
equal endpoint values, and their original error is zero.
-/

namespace NonLocalLib.Application.B7Error
open MeasureTheory Set Filter Topology NonLocalLib.Application.B7Levels NonLocalLib.Application.B7Cancellation
open NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison NonLocalLib.Application.C7Forms NonLocalLib.Application.B7Graph
open NonLocalLib.Application.B7Testing
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k a : E × E → ℝ} {α c D q t : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)

def ratioCost (k a : E × E → ℝ) (w : E → ℝ) (z : E × E) :=
  (a z / Real.sqrt (k z))^2 * w z.1

def active (u : E → ℝ) (t : ℝ) :=
  {z : E × E | u z.1 ≠ u z.2 ∧ t < u z.1 ∧ t < u z.2}

omit [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem measurable_active {u : E → ℝ} (hu : Measurable u) (t : ℝ) :
    MeasurableSet (active u t) :=
  (measurableSet_eq_fun (hu.comp measurable_fst) (hu.comp measurable_snd)).compl.inter
    ((measurableSet_lt measurable_const (hu.comp measurable_fst)).inter
    (measurableSet_lt measurable_const (hu.comp measurable_snd)))

variable (h : Bounds Ω k a α c D q)

include h

theorem ratio_bound {w : E → ℝ} (hm : Measurable w) (hw : Integrable w)
    (hp : ∀ x, 0 ≤ w x) :
    Integrable (ratioCost k a w) ν ∧ (∫ z, ratioCost k a w z ∂ν) ≤ D^2 * ∫ x, w x := by
  have hk := h.meas_k
  have ha := h.ma
  have m : Measurable (ratioCost k a w) := by unfold ratioCost; fun_prop
  have h₁ : 0 ≤ᵐ[ν] ratioCost k a w :=
    Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hp _)
  have hl : (∫⁻ z, ENNReal.ofReal (ratioCost k a w z) ∂ν) ≤
      ENNReal.ofReal (D^2 * ∫ x, w x) := by
    rw [lintegral_prod _ m.ennreal_ofReal.aemeasurable, ENNReal.ofReal_mul (sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hw (Eventually.of_forall hp),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [h.row] with x hx
    simp only [ratioCost, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_left hx _
  have hi : Integrable (ratioCost k a w) ν := ⟨m.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h₁).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₁,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (integral_nonneg hp))] at hl
  exact ⟨hi,hl⟩

theorem rough {u : E → ℝ} (hu : Measurable u) {t : ℝ}
    (hi : Integrable (fun x => clip u t x ^ 2)) :
    Integrable (excess k a q t u) ν ∧
    (∫ z, excess k a q t u z ∂ν) ≤ (1/(4*q)*D^2)*mass (clip u t) volume := by
  have ht := measurable_clip hu t
  obtain ⟨h₁,h₂⟩ := ratio_bound h (w := fun x => clip u t x^2)
    (by fun_prop) hi (fun _ => sq_nonneg _)
  have h₃ := h₁.const_mul (1/(4*q))
  have hn : 0 ≤ᵐ[ν] excess k a q t u :=
    Eventually.of_forall fun _ => B7Pair.nonneg h.strict _ _ _ _ _
  have hl : excess k a q t u ≤ᵐ[ν] fun z => 1/(4*q) * ratioCost k a
      (fun x => clip u t x^2) z :=
    Eventually.of_forall fun _ => B7Pair.rough h.strict _ _ _ _ _
  have he := Integrable.mono' h₃ (measurable_excess h hu t).aestronglyMeasurable
    (show ∀ᵐ z ∂ν, ‖excess k a q t u z‖ ≤ _ from by
      filter_upwards [hn,hl] with z hz hz'
      rw [Real.norm_eq_abs,abs_of_nonneg hz]
      exact hz')
  refine ⟨he,(integral_mono_ae he h₃ hl).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (by have := h.strict; positivity)

theorem tail (hΩ : MeasurableSet Ω) (u : (model Ω k a).space)
    {M : ℝ} (hu : ∀ᵐ x ∂volume, (model Ω k a).state u x ≤ M) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 M)) (ht' : ∀ n, t n < M) :
    let f := ⇑((model Ω k a).state u)
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧ (∀ n, 0 ≤ B n) ∧ ∀ n, 0 ≤ t n →
      (∫ z, excess k a q (t n) f z ∂ν) ≤ (M-t n)^2 * B n := by
  intro f
  have hm : Measurable f := (Lp.stronglyMeasurable _).measurable
  let w := Ω.indicator (fun _ => (1:ℝ))
  have hw : Integrable w := (integrableOn_const h.finite).integrable_indicator hΩ
  have mw : Measurable w := measurable_const.indicator hΩ
  have hq := h.strict
  let F (z : E × E) := 1/(4*q) * ratioCost k a w z
  have hF : Integrable F ν :=
    (ratio_bound h mw hw (fun _ => indicator_nonneg (by intros; exact zero_le_one) _)).1.const_mul _
  have hp (z : E × E) : 0 ≤ F z :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
      (indicator_nonneg (by intros; exact zero_le_one) _))
  let G (n : ℕ) := (active f (t n)).indicator F
  have hG (n : ℕ) : Integrable (G n) ν := hF.indicator (measurable_active hm _)
  have hn (n : ℕ) (z : E × E) : 0 ≤ G n z := indicator_nonneg (fun _ _ => hp _) _
  have lim : ∀ᵐ z ∂ν, Tendsto (fun n => G n z) atTop (𝓝 0) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
      Measure.quasiMeasurePreserving_snd.ae hu] with z hx hy
    by_cases he : f z.1 = f z.2
    · simp [G,active,he]
    have lt : min (f z.1) (f z.2) < M := by
      rcases lt_or_gt_of_ne he with ha|ha
      · exact (min_le_left _ _).trans_lt (ha.trans_le hy)
      exact (min_le_right _ _).trans_lt (ha.trans_le hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (lt_mem_nhds lt)] with n hh
    exact (indicator_of_notMem (show z ∉ active f (t n) from fun ha =>
      hh.not_ge (lt_min ha.2.1 ha.2.2).le) F).symm
  refine ⟨fun n => ∫ z, G n z ∂ν,?_,fun n => integral_nonneg (hn n),?_⟩
  · have hd (n : ℕ) : ∀ᵐ z ∂ν, ‖G n z‖ ≤ F z := by
      filter_upwards with z
      rw [Real.norm_eq_abs,abs_of_nonneg (hn n z)]
      unfold G
      by_cases hz : z ∈ active f (t n)
      · rw [indicator_of_mem hz]
      rw [indicator_of_notMem hz]
      exact hp _
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ => (0:ℝ)) F (fun n => (hG n).aestronglyMeasurable) hF hd lim
  intro n ht₀
  have h₁ : Integrable (excess k a q (t n) f) ν := by
    obtain ⟨v,hv⟩ := h.truncation u ht₀
    exact (rough h hm ((integrable_sq ((model Ω k a).state v)).congr
      (hv.mono fun _ hx => congrArg (·^2) hx))).1
  rw [← integral_const_mul]
  refine integral_mono_ae h₁ ((hG n).const_mul _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_fst.ae ((model Ω k a).outside u)] with z hx ho
  by_cases hz : z ∈ active f (t n)
  · have hmem : z.1 ∈ Ω := by
      by_contra h'
      exact hz.2.1.not_ge ((ho h').trans_le ht₀)
    have hsq : clip f (t n) z.1 ^ 2 ≤ (M-t n)^2 := by
      apply pow_le_pow_left₀ (le_max_right _ _)
      exact max_le (sub_le_sub_right hx _) (sub_nonneg.mpr (ht' n).le)
    refine (B7Pair.rough hq _ _ _ _ _).trans ?_
    simp only [G,indicator_of_mem hz,F,ratioCost,w,indicator_of_mem hmem,mul_one]
    rw [mul_comm ((M-t n)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (by positivity)
  have hzero : excess k a q (t n) f z = 0 := by
    by_cases he : f z.1 = f z.2
    · simp [excess,B7Pair.error,he]
    by_cases hx' : t n < f z.1
    · have hy' : f z.2 ≤ t n := le_of_not_gt (fun hh => hz ⟨he,hx',hh⟩)
      simp [excess,B7Pair.error,he,max_eq_right (sub_nonpos.mpr hy')]
    have hy' := le_of_not_gt hx'
    simp [excess,B7Pair.error,he,max_eq_right (sub_nonpos.mpr hy')]
  rw [hzero]
  exact mul_nonneg (sq_nonneg _) (hn _ _)

end NonLocalLib.Application.B7Error

/-!
# B7 · Weak maximum principle with strict kernel comparison

Positive upper levels have a uniform lower volume from the fractional
energy. This contradicts the vanishing unequal-pair remainder, even if
the essential supremum is attained on a positive-measure plateau.
-/

namespace NonLocalLib.Application.B7Principle
open MeasureTheory Set Filter Topology NonLocalLib.Application.B7Levels NonLocalLib.Application.B7Cancellation
open NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Forms NonLocalLib.Application.B7Graph NonLocalLib.Application.B7Testing
open NonLocalLib.Application.B7Error NonLocalLib.Application.B7Concentration
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k a : E × E → ℝ} {α c D q : ℝ}

-- claim: B7-t4-1@1
/-- Theorem 4.1, p. 16. The maximum bound holds almost everywhere for
energy-space representatives. The comparison ratio is at most 1−4q
for some q>0. No sign condition on truncated rows is used. -/
theorem maximum (hΩ : MeasurableSet Ω) (h : Bounds Ω k a α c D q)
    (u : (model Ω k a).space) (weak : ∀ v, form h.comparison u v ≤ 0) :
    ∀ᵐ x ∂volume, (model Ω k a).state u x ≤ 0 := by
  let d := model Ω k a
  let f := ⇑(d.state u)
  have hm : Measurable f := (Lp.stronglyMeasurable _).measurable
  have hq := h.strict
  have hi (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x => clip f t x ^ 2) := by
    obtain ⟨v,hv⟩ := h.truncation u ht
    exact (integrable_sq (d.state v)).congr (hv.mono fun _ hx => congrArg (·^2) hx)
  have H : Estimates f Ω α (q*c) (1/(4*q)*D^2) := by
    refine ⟨hm,d.outside u,h.finite,hi,?_,?_⟩
    · intro t ht
      obtain ⟨he,hb⟩ := rough h hm (hi t ht)
      exact (level_estimate h u weak ht he).trans (ENNReal.ofReal_le_ofReal hb)
    intro M hu t ht ht'
    obtain ⟨B,hB,hp,hb⟩ := tail h hΩ u hu t ht ht'
    refine ⟨B,hB,hp,fun n hn => ?_⟩
    have he := (rough h hm (hi (t n) hn)).1
    exact (level_estimate h u weak hn he).trans (ENNReal.ofReal_le_ofReal (hb n hn))
  exact H.maximum h.order (mul_pos hq h.pos) (by positivity)

#print axioms maximum

theorem homogeneous (hΩ : MeasurableSet Ω) (h : Bounds Ω k a α c D q)
    (u : (model Ω k a).space) (hu : form h.comparison u = 0) : u = 0 := by
  let d := model Ω k a
  have hm := maximum hΩ h u (fun v => by rw [hu]; simp)
  have hn := maximum hΩ h (-u) (fun v => by rw [map_neg,hu]; simp)
  have h₀ : d.state u = 0 := by
    apply Lp.ext
    rw [map_neg] at hn
    filter_upwards [hm,hn,Lp.coeFn_neg (d.state u), Lp.coeFn_zero ℝ 2 (volume : Measure E)]
      with x hx hy he hz
    rw [he,Pi.neg_apply] at hy
    exact (le_antisymm hx (neg_nonpos.mp hy)).trans hz.symm
  have h₁ : d.field u = 0 := by
    apply Lp.ext
    have he : ⇑(d.state u) =ᵐ[volume] (0:E → ℝ) := by rw [h₀]; exact Lp.coeFn_zero _ _ _
    refine (d.field_eq u).trans ((d.grad_congr d.k he).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    filter_upwards with z
    simp [Data.grad,Data.inc]
  have H := d.norm_eq u
  rw [h₀,h₁,norm_zero,norm_zero] at H
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])

end NonLocalLib.Application.B7Principle
