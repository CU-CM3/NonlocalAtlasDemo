module

public import NonLocalLib.Application.F10
public import NonLocalLib.Application.F5RoundTwo
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import NonLocalLib.Application.F8Radial
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

/-!
# F10 · Hilbert space of ordered incident pairs

The state is measured only on Ω. To close the graph, choose a single
interior anchor at which the states and almost every incident gradient
converge along a common subsequence. This recovers the values on the
whole exterior without imposing global L² integrability.
-/

namespace NonLocalLib.Application.F10Graph
open MeasureTheory Set Filter Topology NonLocalLib.Application.F5
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)} {s : ℝ}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)
local notation "X" => Lp ℝ 2 (volume : Measure R)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure R) (volume : Measure R))
local notation "Z" => WithLp 2 (X × Y)

def kernel (s : ℝ) (z : R × R) := ‖z.1-z.2‖ ^ (-(n:ℝ)-2*s)

def incident (Ω : Set R) := {z : R × R | z.1 ∈ Ω ∨ z.2 ∈ Ω}

def rate (Ω : Set R) (s : ℝ) :=
  (incident Ω).indicator (fun z => Real.sqrt (kernel s z))

def gradient (Ω : Set R) (s : ℝ) (u : R → ℝ) (z : R × R) :=
  rate Ω s z * (u z.1-u z.2)

def represents (Ω : Set R) (s : ℝ) (z : Z) (u : R → ℝ) :=
  Measurable u ∧ ⇑z.fst =ᵐ[volume] Ω.indicator u ∧ ⇑z.snd =ᵐ[ν] gradient Ω s u

def space (Ω : Set R) (s : ℝ) : Submodule ℝ Z where
  carrier := {z | ∃ u : R → ℝ, represents Ω s z u}
  zero_mem' := by
    refine ⟨fun _ => 0,measurable_const,?_,?_⟩
    · refine (Lp.coeFn_zero _ _ _).trans ?_
      filter_upwards with x
      simp
    refine (Lp.coeFn_zero _ _ _).trans ?_
    filter_upwards with z
    simp [gradient]
  add_mem' := by
    rintro a b ⟨u,mu,hu,gu⟩ ⟨v,mv,hv,gv⟩
    refine ⟨fun x => u x+v x,mu.add mv,?_,?_⟩
    · refine (Lp.coeFn_add a.fst b.fst).trans ?_
      filter_upwards [hu,hv] with x hx hy
      by_cases h : x ∈ Ω <;> simp [hx,hy,h]
    refine (Lp.coeFn_add a.snd b.snd).trans ?_
    filter_upwards [gu,gv] with z hz hw
    simp only [Pi.add_apply,hz,hw,gradient,add_sub_add_comm,mul_add]
  smul_mem' := by
    rintro c a ⟨u,mu,hu,gu⟩
    refine ⟨fun x => c*u x,measurable_const.mul mu,?_,?_⟩
    · refine (Lp.coeFn_smul c a.fst).trans ?_
      filter_upwards [hu] with x hx
      by_cases h : x ∈ Ω <;> simp [hx,h]
    refine (Lp.coeFn_smul c a.snd).trans ?_
    filter_upwards [gu] with z hz
    simp only [Pi.smul_apply,hz,gradient,smul_eq_mul]
    ring

omit [NeZero n] in
theorem rate_positive {x y : R} (hx : x ∈ Ω) (hy : y ≠ x) :
    0 < rate Ω s (x,y) := by
  rw [rate,indicator_of_mem (show (x,y) ∈ incident Ω from Or.inl hx)]
  exact Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)) _)

omit [NeZero n] in
theorem measurable_rate (hΩ : MeasurableSet Ω) (s : ℝ) :
    Measurable (rate Ω s) := by
  refine Measurable.indicator ?_ ((measurable_fst hΩ).union (measurable_snd hΩ))
  unfold kernel
  fun_prop

theorem closed (hΩ : MeasurableSet Ω) (hpos : 0 < volume Ω) (s : ℝ) :
    IsClosed (space Ω s : Set Z) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha h
  choose u hu using fun i => (show ∃ f, represents Ω s (a i) f from ha i)
  have hx := ((WithLp.fstL 2 ℝ X Y).continuous.tendsto b).comp h
  have hy := ((WithLp.sndL 2 ℝ X Y).continuous.tendsto b).comp h
  change Tendsto (fun i => (a i).fst) atTop (𝓝 b.fst) at hx
  change Tendsto (fun i => (a i).snd) atTop (𝓝 b.snd) at hy
  obtain ⟨φ,hφ,hw⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hg⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hy.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  let τ (i : ℕ) := φ (ψ i)
  have hf : ∀ᵐ x ∂volume, Tendsto (fun i => Ω.indicator (u (τ i)) x)
      atTop (𝓝 (b.fst x)) := by
    filter_upwards [hw, ae_all_iff.mpr (fun i => (hu i).2.1)] with x h₁ h₂
    simp_rw [← h₂]
    exact h₁.comp hψ.tendsto_atTop
  have hj : ∀ᵐ z ∂ν, Tendsto (fun i => gradient Ω s (u (τ i)) z)
      atTop (𝓝 (b.snd z)) := by
    filter_upwards [hg, ae_all_iff.mpr (fun i => (hu i).2.2)] with z h₁ h₂
    simp_rw [← h₂]
    exact h₁
  obtain ⟨x,hx,ha,hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae (hf.and (Measure.ae_ae_of_ae_prod hj)))
  simp only [indicator_of_mem hx] at ha
  let f (y : R) := b.fst x - b.snd (x,y) / rate Ω s (x,y)
  have mf : Measurable f := by
    have mb := (Lp.stronglyMeasurable b.snd).measurable
    have mr := measurable_rate hΩ s
    unfold f
    fun_prop
  have lim : ∀ᵐ y ∂volume, Tendsto (fun i => u (τ i) y) atTop (𝓝 (f y)) := by
    filter_upwards [hrow,Measure.ae_ne _ x] with y hy he
    have hp := rate_positive (s := s) hx he
    refine (ha.sub (hy.div_const (rate Ω s (x,y)))).congr' (Eventually.of_forall ?_)
    intro i
    rw [gradient,mul_div_cancel_left₀ _ hp.ne',sub_sub_cancel]
  refine ⟨f,mf,?_,?_⟩
  · filter_upwards [hf,lim] with z hz hlim
    apply tendsto_nhds_unique hz
    by_cases h : z ∈ Ω
    · simpa only [indicator_of_mem h] using hlim
    simp [h]
  filter_upwards [hj, Measure.quasiMeasurePreserving_fst.ae lim,
    Measure.quasiMeasurePreserving_snd.ae lim] with z hz h₁ h₂
  exact tendsto_nhds_unique hz ((h₁.sub h₂).const_mul (rate Ω s z))

def state (Ω : Set R) (s : ℝ) : space Ω s →L[ℝ] X :=
  (WithLp.fstL 2 ℝ X Y).comp (space Ω s).subtypeL

def field (Ω : Set R) (s : ℝ) : space Ω s →L[ℝ] Y :=
  (WithLp.sndL 2 ℝ X Y).comp (space Ω s).subtypeL

omit [NeZero n] in
theorem norm_eq (u : space Ω s) :
    ‖u‖^2 = ‖state Ω s u‖^2 + ‖field Ω s u‖^2 := WithLp.prod_norm_sq_eq_of_L2 u.val

def mean (Ω : Set R) (s : ℝ) (one : space Ω s) :=
  (volume.real Ω)⁻¹ • ((innerSL ℝ (state Ω s one)).comp (state Ω s))

def form (Ω : Set R) (s c : ℝ) :=
  (c/2) • (NonLocalLib.Kernel.Variational.pivotLoad (field Ω s)).comp (field Ω s)

end NonLocalLib.Application.F10Graph

/-!
# F10 · Constants and coercivity of the Neumann graph form

Interior pairs alone control the L² norm of a zero-mean function.
No pointwise constraint on the exterior values is imposed.
-/

namespace NonLocalLib.Application.F10Poincare
open MeasureTheory Set Filter Metric Topology NonLocalLib.Application.F5 NonLocalLib.Application.F10Graph
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {Ω : Set (Space n)} {s : ℝ}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)
local notation "X" => Lp ℝ 2 (volume : Measure R)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure R) (volume : Measure R))

def admissible (Ω : Set R) (s : ℝ) (u : R → ℝ) :=
  Measurable u ∧ MemLp (Ω.indicator u) 2 volume ∧ MemLp (gradient Ω s u) 2 ν

theorem lift {u : R → ℝ} (hu : admissible Ω s u) :
    ∃ z : space Ω s, represents Ω s z.val u := by
  let z := WithLp.toLp 2 (hu.2.1.toLp _,hu.2.2.toLp _)
  have he : represents Ω s z u := ⟨hu.1,hu.2.1.coeFn_toLp,hu.2.2.coeFn_toLp⟩
  exact ⟨⟨z,⟨u,he⟩⟩,he⟩

theorem constant (s : ℝ) (hΩ : MeasurableSet Ω) (hf : volume Ω ≠ ∞) :
    ∃ z : space Ω s, represents Ω s z.val (fun _ => 1) := by
  refine lift ⟨measurable_const,memLp_indicator_const 2 hΩ.nullMeasurableSet 1 (Or.inr hf),?_⟩
  rw [show gradient Ω s (fun _ => 1) = 0 by ext z; simp [gradient]]
  exact MemLp.zero

theorem norm_integral {A : Type*} [MeasurableSpace A] {μ : Measure A} (f : Lp ℝ 2 μ) :
    ‖f‖^2 = ∫ x, f x^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem integrable_sq {A : Type*} [MeasurableSpace A] {μ : Measure A} (f : Lp ℝ 2 μ) :
    Integrable (fun x => f x^2) μ :=
  (memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)

theorem norm_state (hΩ : MeasurableSet Ω) (u : space Ω s) :
    ‖state Ω s u‖^2 = ∫ x in Ω, state Ω s u x ^ 2 := by
  obtain ⟨f,_,hx,_⟩ := u.property
  rw [norm_integral,← integral_indicator hΩ]
  apply integral_congr_ae
  filter_upwards [hx] with x he
  change state Ω s u x = _ at he
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h]
  simp [he,h]

variable {one : space Ω s}

theorem mean_apply (hΩ : MeasurableSet Ω)
    (h1 : represents Ω s one.val (fun _ => 1)) (v : space Ω s) :
    mean Ω s one v = (volume.real Ω)⁻¹ * ∫ x in Ω, state Ω s v x := by
  change (volume.real Ω)⁻¹ * ⟪state Ω s one,state Ω s v⟫ = _
  rw [L2.inner_def,← integral_indicator hΩ]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [h1.2.1] with x hx
  change state Ω s one x = _ at hx
  rw [hx]
  by_cases h : x ∈ Ω <;> simp [h]

theorem mean_one (hΩ : MeasurableSet Ω) (hp : 0 < volume.real Ω)
    (h1 : represents Ω s one.val (fun _ => 1)) : mean Ω s one one = 1 := by
  rw [mean_apply hΩ h1]
  have he : (∫ x in Ω, state Ω s one x) = ∫ _ : R in Ω, (1:ℝ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩ,h1.2.1.filter_mono
      (ae_mono Measure.restrict_le_self)] with x hx he
    exact he.trans (indicator_of_mem hx _)
  rw [he,setIntegral_const,smul_eq_mul,mul_one,inv_mul_cancel₀ hp.ne']

theorem constant_field (h1 : represents Ω s one.val (fun _ => 1)) : field Ω s one = 0 := by
  apply Lp.ext
  refine h1.2.2.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  filter_upwards with z
  simp [gradient]

private theorem lower (hs : 0 < s) (hΩ : MeasurableSet Ω) (hf : volume Ω ≠ ∞)
    (hp : 0 < volume.real Ω) (h1 : represents Ω s one.val (fun _ => 1))
    (v : space Ω s) (hz : mean Ω s one v = 0)
    {L : ℝ} (hl : 0 < L) (hb : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ L) :
    volume.real Ω * ‖state Ω s v‖^2 ≤ L^((n:ℝ)+2*s) * ‖field Ω s v‖^2 := by
  let f := state Ω s v
  let μ := (volume : Measure R).restrict Ω
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  let P := L^((n:ℝ)+2*s)
  have hP : 0 ≤ P := by unfold P; positivity
  have hi : Integrable (⇑f) μ :=
    ((Lp.memLp f).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hj : Integrable (fun x => f x^2) μ := (integrable_sq f).integrableOn
  have he : (∫ x, f x ∂μ) = 0 := by
    rw [mean_apply hΩ h1] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hp.ne')
  have hd : Integrable (fun z : R × R => (f z.1-f z.2)^2) (μ.prod μ) := by
    refine (((hj.comp_fst μ).sub ((hi.mul_prod hi).const_mul 2)).add (hj.comp_snd μ)).congr ?_
    filter_upwards with z
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  have H : volume.real Ω * ‖f‖^2 ≤ ∫ z, (f z.1-f z.2)^2 ∂μ.prod μ := by
    rw [integral_prod _ hd]
    have hv : ‖f‖^2 = ∫ x in Ω, f x^2 := norm_state hΩ v
    rw [hv,← integral_const_mul]
    refine integral_mono (hj.const_mul _) hd.integral_prod_left (fun x => ?_)
    have eq : (∫ y, (f x-f y)^2 ∂μ) =
        ∫ y, f x^2 - 2*f x*f y + f y^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      ring
    have hh : Integrable (fun y => f x^2 - 2*f x*f y) μ :=
      (integrable_const _).sub (hi.const_mul _)
    rw [eq,integral_add hh hj,
      integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,he,mul_zero,
      sub_zero,integral_const,smul_eq_mul]
    have hm : μ.real univ = volume.real Ω := by simp [μ,measureReal_def]
    rw [hm]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  let G (z : R × R) := P * (field Ω s v z)^2
  have hg : Integrable G ν := (integrable_sq (field Ω s v)).const_mul _
  have hb' : (∫ z, G z ∂μ.prod μ) ≤ P * ‖field Ω s v‖^2 := by
    unfold μ
    rw [Measure.prod_restrict,norm_integral,← integral_const_mul]
    exact setIntegral_le_integral hg (Eventually.of_forall fun _ => mul_nonneg hP (sq_nonneg _))
  obtain ⟨w,_,hw,gw⟩ := v.property
  have hx : ∀ᵐ x ∂μ, x ∈ Ω ∧ f x = w x := by
    filter_upwards [ae_restrict_mem hΩ,hw.filter_mono (ae_mono Measure.restrict_le_self)]
      with x hx he
    exact ⟨hx,he.trans (indicator_of_mem hx _)⟩
  refine H.trans ((integral_mono_ae hd ?_ ?_).trans hb')
  · unfold μ
    rw [Measure.prod_restrict]
    exact hg.integrableOn
  have hμ : μ.prod μ ≤ ν := by unfold μ; rw [Measure.prod_restrict]; exact Measure.restrict_le_self
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_snd.ae hx,gw.filter_mono (ae_mono hμ)] with z h₁ h₂ hz
  change field Ω s v z = _ at hz
  unfold G
  rw [h₁.2,h₂.2,hz,gradient,rate,indicator_of_mem
    (show z ∈ incident Ω from Or.inl h₁.1),mul_pow,
    Real.sq_sqrt (by unfold kernel; positivity),← mul_assoc]
  rcases eq_or_ne z.1 z.2 with e|e
  · simp [e]
  apply le_mul_of_one_le_left (sq_nonneg _)
  have hd' := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  unfold P kernel
  rw [show -(n:ℝ)-2*s = -((n:ℝ)+2*s) by ring,Real.rpow_neg hd'.le,
    ← div_eq_mul_inv,one_le_div (by positivity)]
  refine Real.rpow_le_rpow hd'.le ?_ (by positivity)
  rw [← dist_eq_norm]
  exact hb _ h₁.1 _ h₂.1

theorem coercivity (hs : 0 < s) (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hp : 0 < volume.real Ω) (h1 : represents Ω s one.val (fun _ => 1))
    {c : ℝ} (hc : 0 < c) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : space Ω s, mean Ω s one v = 0 → m*‖v‖^2 ≤ form Ω s c v v := by
  obtain ⟨L,hL⟩ := Metric.isBounded_iff.mp hb
  let A := (max 1 L)^((n:ℝ)+2*s)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(c/2)*volume.real Ω/(A+volume.real Ω),by positivity,fun v hv => ?_⟩
  have hi : volume.real Ω * ‖state Ω s v‖^2 ≤ A * ‖field Ω s v‖^2 :=
    lower hs hΩ hb.measure_lt_top.ne hp h1 v hv (lt_of_lt_of_le one_pos (le_max_left _ _))
      (fun x hx y hy => (hL hx hy).trans (le_max_right _ _))
  change _ ≤ (c/2) * ⟪field Ω s v,field Ω s v⟫
  rw [real_inner_self_eq_norm_sq,norm_eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hi hc.le]

end NonLocalLib.Application.F10Poincare

/-!
# F10 · a single integrable majorant for the smooth Neumann lift

Only the values of the lift are assumed bounded on the full space.
Derivative bounds are taken on a compact enlargement of the domain.
-/

namespace NonLocalLib.Application.F10Smooth
open MeasureTheory Set Metric NonLocalLib.Application.F5 NonLocalLib.Application.F10Graph
open NonLocalLib.Application.F8Radial
open scoped ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)} {s : ℝ}

local notation "R" => Space n

def stepSize (z : R) := min ‖z‖ 1

def evenDiff (ψ : R → ℝ) (x z : R) := 2 * ψ x - ψ (x+z) - ψ (x-z)

def weight (s : ℝ) (z : R) := ‖z‖ ^ (-(n:ℝ)-2*s)

def cost (s : ℝ) (z : R) := weight s z * stepSize z ^ 2

structure Bounds (Ω : Set R) (ψ : R → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  meas : Measurable ψ
  bound : ∀ x, |ψ x| ≤ M
  first : ∀ x ∈ Ω, ∀ z, |ψ x - ψ (x+z)| ≤ M * stepSize z
  second : ∀ x ∈ Ω, ∀ z, |evenDiff ψ x z| ≤ M * stepSize z ^ 2

omit [NeZero n] in
theorem step_nonneg (z : R) : 0 ≤ stepSize z := by
  exact le_min (norm_nonneg _) zero_le_one

omit [NeZero n] in
theorem weight_nonneg (s : ℝ) (z : R) : 0 ≤ weight s z :=
  Real.rpow_nonneg (norm_nonneg _) _

omit [NeZero n] in
theorem cost_nonneg (s : ℝ) (z : R) : 0 ≤ cost s z :=
  mul_nonneg (weight_nonneg _ _) (sq_nonneg _)

theorem cost_integrable (hs : 0 < s) (h1 : s < 1) :
    Integrable (cost s : R → ℝ) := by
  refine ⟨(show Measurable (cost s : R → ℝ) by
    unfold cost weight stepSize
    fun_prop).aestronglyMeasurable, ?_⟩
  have eq (z : R) : ‖cost s z‖ₑ =
      ENNReal.ofReal (NonLocalLib.Kernel.Fractional.weight (2*s) z * variation 1 ‖z‖) := by
    rw [Real.eNorm_eq_ofReal (cost_nonneg s z)]
    simp only [cost, weight, NonLocalLib.Kernel.Fractional.weight, Space,
      finrank_euclideanSpace_fin, variation, stepSize]
    by_cases h : ‖z‖ ≤ 1
    · simp [h]
    simp [h, min_eq_right (le_of_not_ge h)]
  unfold HasFiniteIntegral
  simp_rw [eq]
  rw [integral_cost hs h1 zero_lt_one le_rfl]
  exact ENNReal.ofReal_lt_top

omit [NeZero n] in
theorem smooth {ψ : R → ℝ} (hψ : ContDiff ℝ 2 ψ) (hval : ∃ B, ∀ x, |ψ x| ≤ B)
    (hb : Bornology.IsBounded Ω) : ∃ M, Bounds Ω ψ M := by
  obtain ⟨B,hB⟩ := hval
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0:R)).mp hb
  let D := fderiv ℝ ψ
  have hd : ContDiff ℝ 1 D := hψ.fderiv_right (by norm_num)
  have hc := isCompact_closedBall (0:R) (r+1)
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuousOn
    (hd.continuous_fderiv (by norm_num)).continuousOn
  let M := max (max (4*B) L) (2*|H|)
  have b : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have m : 4*B ≤ M := (le_max_left _ L).trans (le_max_left _ _)
  have l : L ≤ M := (le_max_right (4*B) L).trans (le_max_left _ _)
  have h : 2*|H| ≤ M := le_max_right _ _
  have inBall (x : R) (hx : x ∈ Ω) (z : R) (hz : ‖z‖ ≤ 1) :
      closedBall x ‖z‖ ⊆ closedBall (0:R) (r+1) := by
    intro y hy
    exact (dist_triangle y x 0).trans (by
      have h₀ := mem_closedBall.mp (hr hx)
      have h₁ := mem_closedBall.mp hy
      linarith)
  have plus (x z : R) : x+z ∈ closedBall x ‖z‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have remainder (x : R) (hx : x ∈ Ω) (z : R) (hz : ‖z‖ ≤ 1) :
      |ψ (x+z) - ψ x - D x z| ≤ |H| * ‖z‖^2 := by
    have bound (y : R) (hy : y ∈ closedBall x ‖z‖) : ‖D y - D x‖ ≤ |H| * ‖z‖ := by
      have hy' := mem_closedBall.mp hy
      rw [dist_eq_norm] at hy'
      exact ((convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le
        (fun a _ => hd.differentiable (by norm_num) a)
        (fun a ha => (hH a (inBall x hx z hz ha)).trans (le_abs_self H))
        (mem_closedBall_self (norm_nonneg z)) hy).trans
        (mul_le_mul_of_nonneg_left hy' (abs_nonneg H))
    have t := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun a _ => hψ.differentiable (by norm_num) a) bound
      (mem_closedBall_self (norm_nonneg z)) (plus x z)
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, sq, mul_assoc] using t
  refine ⟨M, by linarith, hψ.continuous.measurable, fun x => (hB x).trans (by linarith),
    fun x hx z => ?_, fun x hx z => ?_⟩
  · by_cases hz : ‖z‖ ≤ 1
    · have t := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le
        (fun a _ => hψ.differentiable (by norm_num) a)
        (fun a ha => (hL a (inBall x hx z hz ha)).trans l)
        (mem_closedBall_self (norm_nonneg z)) (plus x z)
      rw [abs_sub_comm]
      simpa only [stepSize, min_eq_left hz, Real.norm_eq_abs, add_sub_cancel_left] using t
    rw [stepSize, min_eq_right (le_of_not_ge hz), mul_one]
    exact (abs_sub _ _).trans (by linarith [hB x,hB (x+z)])
  by_cases hz : ‖z‖ ≤ 1
  · have t := remainder x hx z hz
    have u := remainder x hx (-z) (by simpa using hz)
    rw [map_neg, norm_neg, ← sub_eq_add_neg] at u
    rw [stepSize, min_eq_left hz, evenDiff, abs_le]
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖z‖)
    constructor <;> linarith [(abs_le.mp t).1,(abs_le.mp t).2,(abs_le.mp u).1,(abs_le.mp u).2]
  rw [stepSize, min_eq_right (le_of_not_ge hz), one_pow, mul_one, evenDiff, abs_le]
  have t := abs_le.mp (hB x)
  have u := abs_le.mp (hB (x+z))
  have v := abs_le.mp (hB (x-z))
  constructor <;> linarith

end NonLocalLib.Application.F10Smooth
