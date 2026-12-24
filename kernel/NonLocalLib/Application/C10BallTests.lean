module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Region
public import NonLocalLib.Application.C10RoundTwoBalls
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Average NonLocalLib.Application.C10.Derivative NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Balls

variable {n : ℕ} {s : ℝ} {r : ℝ} {B : Set (Space n)}

def outward (s : ℝ) (B : Set (Space n)) :=
  (B ×ˢ Bᶜ).indicator (fun p => ENNReal.ofReal (weight s (p.2-p.1)))

theorem measurableOut (s : ℝ) (hB : MeasurableSet B) : Measurable (outward s B) := by
  unfold outward
  apply Measurable.indicator _ (hB.prod hB.compl)
  unfold weight
  fun_prop

theorem oneDirection (s : ℝ) (hB : MeasurableSet B) :
    (∫⁻ p, outward s B p ∂volume.prod volume) =
      ∫⁻ x in B, ∫⁻ y in Bᶜ, ENNReal.ofReal (weight s (y-x)) := by
  unfold outward
  rw [lintegral_indicator (hB.prod hB.compl),← Measure.prod_restrict]
  apply lintegral_prod
  apply Measurable.aemeasurable
  unfold weight
  fun_prop

/-- The two oriented jumps of an indicator contribute equally. -/
theorem jumpIntegral (s : ℝ) (hB : MeasurableSet B) :
    (∫⁻ p, ‖jump s (charField B) p‖ₑ ∂volume.prod volume) =
      2 * (∫⁻ x in B, ∫⁻ y in Bᶜ, ENNReal.ofReal (weight s (y-x))) := by
  let G := fun p => outward s B p + outward s B p.swap
  have hm := measurableOut s hB
  have hg : Measurable G := hm.add (hm.comp measurable_swap)
  have he (p : Space n × Space n) : ‖jump s (charField B) p‖ₑ = G (p.1,p.1+p.2) := by
    obtain ⟨x,z⟩ := p
    rw [Real.eNorm_eq_ofReal (by unfold jump weight; positivity)]
    by_cases h : x ∈ B <;> by_cases h' : x+z ∈ B <;>
      simp [G,outward,jump,charField,h,h',weight]
  simp_rw [he]
  rw [(measurePreserving_prod_add volume volume).lintegral_comp hg, ← oneDirection s hB,two_mul]
  unfold G
  rw [lintegral_add_left hm,Measure.measurePreserving_swap.lintegral_comp hm]

#print axioms jumpIntegral

/-- Uniform fractional perimeter estimate for every ball. -/
theorem ballJumps [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Space n) (r : ℝ), 0 < r →
      Integrable (jump s (charField (ball a r))) (volume.prod volume) ∧
      seminorm s (charField (ball a r)) ≤ C * r^((n:ℝ)-s) := by
  obtain ⟨C,hC,h⟩ := NonLocalLib.Kernel.BallCut.ballInteraction (E:=Space n) hs hs'
  refine ⟨2*C,by positivity,?_⟩
  intro a r hr
  let w := charField (ball a r)
  have hm : Measurable w := measurable_const.indicator measurableSet_ball
  have h₁ : (∫⁻ p, ‖jump s w p‖ₑ ∂volume.prod volume) ≤
      ENNReal.ofReal (2*C*r^((n:ℝ)-s)) := by
    rw [jumpIntegral s measurableSet_ball,mul_assoc,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    simpa [Space] using mul_le_mul_of_nonneg_left (h a r hr)
      (by positivity : 0 ≤ (2:ENNReal))
  refine ⟨⟨(Cutoffs.measJump s hm).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr (h₁.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  unfold seminorm
  have hnn (p) : ‖jump s w p‖ = jump s w p :=
    Real.norm_of_nonneg (by unfold jump weight; positivity)
  refine (le_of_eq ?_).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) h₁)
  rw [← integral_norm_eq_lintegral_eNorm (Cutoffs.measJump s hm).aestronglyMeasurable]
  simp only [hnn]
  rfl

#print axioms ballJumps

variable {a : Space n} {φ : Space n → Space n} {w : Space n → ℝ}
variable {M : ℝ} {L : ℝ≥0}

def T (s : ℝ) (φ : Space n → Space n) :=
  Function.uncurry (trace (kernel (normalization n s) s) φ)

def tail (s : ℝ) (w : Space n → ℝ) (φ : Space n → Space n)
    (p : Space n × Space n) :=
  (w (p.1+p.2) - w p.1) * ⟪φ (p.1+p.2),kernel (normalization n s) s p.2⟫

theorem tailEstimate (hs : 0 < s) (hs' : s < 1)
    (hb : ∀ x, ‖φ x‖ ≤ M) (p : Space n × Space n) :
    ‖tail s w φ p‖ ≤ M * normalization n s * jump s w p := by
  unfold tail jump
  rw [norm_mul,Real.norm_eq_abs]
  have hk := (norm_inner_le_norm (𝕜:=ℝ) (φ (p.1+p.2)) (kernel (normalization n s) s p.2)).trans
    (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans_eq ?_
  rw [norm_kernel (normalization_pos n hs hs').le hs]
  ring

theorem tailIntegrable (hs : 0 < s) (hs' : s < 1)
    (hm : StronglyMeasurable φ) (hb : ∀ x, ‖φ x‖ ≤ M)
    (hw : StronglyMeasurable w) (hj : Integrable (jump s w) (volume.prod volume)) :
    Integrable (tail s w φ) (volume.prod volume) := by
  have hk := measurable_kernel (E:=Space n) (normalization n s) s
  have h₁ : Measurable (fun p : Space n × Space n => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have ht : StronglyMeasurable (tail s w φ) :=
    ((hw.comp_measurable h₁).sub (hw.comp_measurable measurable_fst)).mul
      ((hm.comp_measurable h₁).inner (hk.comp_measurable measurable_snd))
  exact (hj.const_mul (M*normalization n s)).mono' ht.aestronglyMeasurable
    (ae_of_all _ fun p => tailEstimate hs hs' hb p)

theorem expand (s : ℝ) (w : Space n → ℝ) (φ : Space n → Space n)
    (p : Space n × Space n) :
    T s (fun y => w y • φ y) p = w p.1 * T s φ p + tail s w φ p := by
  simp only [T,Function.uncurry,trace,tail,inner_sub_left,real_inner_smul_left]
  ring

theorem fieldBounds [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hl : LipschitzWith L φ) (hb : ∀ x, ‖φ x‖ ≤ M)
    (hi : Integrable w) (hm : StronglyMeasurable w)
    (hj : Integrable (jump s w) (volume.prod volume)) :
    Integrable (T s (fun y => w y • φ y)) (volume.prod volume) ∧
    Integrable (fun x => w x * div s φ x) ∧
    Integrable (fun x => ⟪φ x,grad s w x⟫) ∧
    Integrable (correction s w φ) ∧
    ∀ᵐ x, Integrable (trace (kernel (normalization n s) s) φ x) ∧
      Integrable (slope (kernel (normalization n s) s) w x) ∧
      Integrable (fun z => (w (x+z)-w x) * trace (kernel (normalization n s) s) φ x z) := by
  let K := kernel (normalization n s) s (E:=Space n)
  have ha := (normalization_pos n hs hs').le
  have hk := measurable_kernel (E:=Space n) (normalization n s) s
  have hφ := hl.continuous.stronglyMeasurable
  have ht := tailIntegrable hs hs' hφ hb hm hj
  have hi' : Integrable (fun z : Space n =>
      majorant (Module.finrank ℝ (Space n)) (normalization n s) s L M ‖z‖) :=
    majorant_integrable hs hs' _ _ _
  have hdom := majorizes ha hs hl hb
  have hp := test_integrable hi hφ hk hi' hdom
  have hq := slope_integrable ha hs hm hj
  have hr := paired_integrable hφ hb hq
  have hco : Integrable (fun p : Space n × Space n =>
      (w (p.1+p.2)-w p.1) * trace K φ p.1 p.2) (volume.prod volume) := by
    apply (ht.sub hr).congr
    filter_upwards with p
    simp only [Pi.sub_apply,tail,trace,K,NonLocalLib.Kernel.Translation.slope,real_inner_smul_right,inner_sub_left]
    ring
  refine ⟨?_,?_,?_,hco.integral_prod_left,?_⟩
  · exact (hp.add ht).congr (ae_of_all _ fun p => (expand s w φ p).symm)
  · simpa only [div,divergence,integral_const_mul] using hp.integral_prod_left
  · apply hr.integral_prod_left.congr
    filter_upwards [hq.prod_right_ae] with x hx
    exact integral_inner hx (φ x)
  · filter_upwards [hq.prod_right_ae,hco.prod_right_ae] with x hx hx'
    exact ⟨trace_integrable hφ hk hi' hdom x,hx,hx'⟩

#print axioms fieldBounds

theorem traceAverage (s : ℝ) (hf : Integrable φ) (i : ℕ) :
    T s (mean (movePoint n) (law n i) φ) =
      mean (moveBase n) (law n i) (T s φ) := by
  funext p
  obtain ⟨x,z⟩ := p
  let K := kernel (normalization n s) s z
  change ⟪(∫ t, φ (x+z-t) ∂law n i) - (∫ t, φ (x-t) ∂law n i),K⟫ =
    ∫ t, ⟪φ (x-t+z)-φ (x-t),K⟫ ∂law n i
  have hj := pointwise hf.locallyIntegrable i (x+z)
  have hi := pointwise hf.locallyIntegrable i x
  have hj' : Integrable (fun t => φ (x+z-t) - φ (x-t)) (law n i) := hj.sub hi
  rw [real_inner_comm,← integral_sub hj hi,← integral_inner hj']
  apply integral_congr_ae
  filter_upwards with t
  rw [add_sub_right_comm,real_inner_comm]

theorem divergenceConvergence (E : Set (Space n)) (s : ℝ) (hf : Integrable φ)
    (hT : Integrable (T s φ) (volume.prod volume)) :
    Tendsto (fun i => ∫ x in E, div s (mean (movePoint n) (law n i) φ) x)
      atTop (𝓝 (∫ x in E, div s φ x)) := by
  have h := l1Converges (moveBase n) hT
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) h
  let ψ := mean (movePoint n) (law n i) φ
  have hU : Integrable (T s ψ) (volume.prod volume) := by
    rw [show ψ = mean (movePoint n) (law n i) φ from rfl,traceAverage s hf]
    exact memLp_one_iff_integrable.mp (meanMemLp _ _ le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hT))
  have hd : Integrable (div s φ) := hT.integral_prod_left
  have hd' : Integrable (div s ψ) := hU.integral_prod_left
  let G := fun p => ‖T s ψ p - T s φ p‖
  have hg : Integrable G (volume.prod volume) := (hU.sub hT).norm
  change ‖(∫ x in E, div s ψ x) - (∫ x in E, div s φ x)‖ ≤
    ∫ p, ‖mean (moveBase n) (law n i) (T s φ) p - T s φ p‖ ∂volume.prod volume
  rw [← traceAverage s hf,← integral_sub hd'.integrableOn hd.integrableOn]
  change _ ≤ ∫ p, G p ∂volume.prod volume
  rw [integral_prod G hg]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_le_integral
    (hd'.sub hd).norm (ae_of_all _ fun _ => norm_nonneg _)).trans ?_)
  apply integral_mono_ae (hd'.sub hd).norm hg.integral_prod_left
  filter_upwards [hU.prod_right_ae,hT.prod_right_ae] with x hu ht
  change ‖(∫ z, T s ψ (x,z)) - (∫ z, T s φ (x,z))‖ ≤ ∫ z, G (x,z)
  rw [← integral_sub hu ht]
  exact norm_integral_le_integral_norm _

#print axioms divergenceConvergence

theorem pointLimit (hf : Integrable φ) (x : Space n) (hc : ContinuousAt φ x) :
    Tendsto (fun i => mean (movePoint n) (law n i) φ x) atTop (𝓝 (φ x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos he)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with i hi
  change dist (∫ z, φ (x-z) ∂law n i) (φ x) < ε
  have he' : (φ x) = ∫ _z, φ x ∂law n i := by simp
  rw [dist_eq_norm]
  have h₀ := pointwise hf.locallyIntegrable i x
  have h₁ : Integrable (fun _ => φ x) (law n i) := integrable_const _
  nth_rw 1 [he']
  rw [← integral_sub h₀ h₁]
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _)
  apply lt_of_le_of_lt _ (show (∫ _z, ε/2 ∂law n i) < ε by simpa using half_lt_self he)
  apply integral_mono_ae (h₀.sub h₁).norm (integrable_const _)
  filter_upwards [inRadius n i] with z hz
  change ‖φ (x-z)-φ x‖ ≤ _
  rw [← dist_eq_norm]
  exact (h (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).trans hi)).le

def cut (a : Space n) (r : ℝ) (φ : Space n → Space n) :=
  fun x => charField (ball a r) x • φ x

theorem cutBound (a : Space n) (r : ℝ) (hb : ∀ x, ‖φ x‖ ≤ M) :
    ∀ x, ‖cut a r φ x‖ ≤ M := by
  intro x
  by_cases h : x ∈ ball a r
  · simpa [cut,charField,h] using hb x
  · simpa [cut,charField,h] using (norm_nonneg _).trans (hb x)

theorem cutIntegrable (a : Space n) (r : ℝ) (hc : Continuous φ) :
    Integrable (cut a r φ) := by
  have he : cut a r φ = (ball a r).indicator φ := by
    funext x
    by_cases h : x ∈ ball a r <;> simp [cut,charField,h]
  rw [he,integrable_indicator_iff measurableSet_ball]
  exact hc.continuousOn.integrableOn_compact (isCompact_closedBall a r)
    |>.mono_set ball_subset_closedBall

theorem cutTSupport (a : Space n) (r : ℝ) (φ : Space n → Space n) (i : ℕ) :
    tsupport (mean (movePoint n) (law n i) (cut a r φ)) ⊆ closedBall a (r+1) := by
  apply closure_minimal _ isClosed_closedBall
  apply Function.support_subset_iff'.mpr
  intro x hx
  apply integral_eq_zero_of_ae
  filter_upwards [inRadius n i] with z hz
  have h : x-z ∉ ball a r := by
    intro h
    apply hx
    have hr : radius i ≤ 1 := by
      unfold radius
      rw [one_div]
      exact inv_le_one_of_one_le₀ (by simp)
    rw [mem_closedBall]
    refine (dist_triangle _ (x-z) _).trans ?_
    rw [add_comm]
    apply add_le_add (mem_ball.mp h).le
    simpa [dist_eq_norm] using (mem_ball.mp hz).le.trans hr
  simp [movePoint,cut,charField,h]

theorem cutLimit (a : Space n) (r : ℝ) (hc : Continuous φ)
    (x : Space n) (hx : x ∉ sphere a r) :
    Tendsto (fun i => mean (movePoint n) (law n i) (cut a r φ) x)
      atTop (𝓝 (cut a r φ x)) := by
  apply pointLimit (cutIntegrable a r hc)
  rcases lt_or_gt_of_ne (show dist x a ≠ r from hx) with h|h
  · apply hc.continuousAt.congr
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr h)] with y hy
    simp [cut,charField,hy]
  · apply continuousAt_const (y:=(0:Space n)) |>.congr
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (show x ∈ (closedBall a r)ᶜ from fun hx => h.not_ge (mem_closedBall.mp hx))]
      with y hy
    have h' : y ∉ ball a r := fun hy' => hy (ball_subset_closedBall hy')
    simp [cut,charField,h']

variable {E Ω : Set (Space n)}
variable {μ : Measure (Space n)} {v : Space n → Space n}

theorem cutPairLimit [IsFiniteMeasure μ] (hv : Integrable v μ)
    (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) (hμ : μ (sphere a r) = 0)
    (hc : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ M) :
    Tendsto (fun i => ∫ x, ⟪mean (movePoint n) (law n i) (cut a r φ) x,v x⟫ ∂μ)
      atTop (𝓝 (∫ x in ball a r, ⟪φ x,v x⟫ ∂μ)) := by
  let u := fun i => mean (movePoint n) (law n i) (cut a r φ)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun i => ⟪u i x,v x⟫) atTop (𝓝 ⟪cut a r φ x,v x⟫) := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∉ sphere a r from by rw [ae_iff]; simpa only [not_not,ofPred_mem_eq] using hμ] with x hx
    exact (cutLimit a r hc x hx).inner tendsto_const_nhds
  have hi := cutIntegrable a r hc
  have hbound (i : ℕ) : ∀ᵐ x ∂μ, ‖⟪u i x,v x⟫‖ ≤ M := by
    filter_upwards [hn] with x hx
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,mul_one]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hit := pointwise hi.locallyIntegrable i x
    refine (integral_mono hit.norm (integrable_const M) (fun z => cutBound a r hb (x-z))).trans ?_
    simp
  have ht := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun i x => ⟪u i x,v x⟫) (f:=fun x => ⟪cut a r φ x,v x⟫) (fun _ => M)
    (fun i => (smooth hi.locallyIntegrable i).continuous.aestronglyMeasurable.inner hv.1)
    (integrable_const M) hbound hlim
  have he : (∫ x, ⟪cut a r φ x,v x⟫ ∂μ) = ∫ x in ball a r, ⟪φ x,v x⟫ ∂μ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ ball a r <;> simp [cut,charField,h]
  rw [he] at ht
  exact ht

theorem cutIdentity [IsFiniteMeasure μ] (hE : MeasurableSet E)
    (hv : OnRegion s E Ω μ v) (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1)
    (hu : closedBall a (r+1) ⊆ Ω) (hμ : μ (sphere a r) = 0)
    (hc : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ M)
    (hT : Integrable (T s (cut a r φ)) (volume.prod volume)) :
    (∫ x in E, div s (cut a r φ) x) = -(∫ x in ball a r, ⟪φ x,v x⟫ ∂μ) := by
  have hi := cutIntegrable a r hc
  apply tendsto_nhds_unique (divergenceConvergence E s hi hT)
  apply (cutPairLimit hv.1 hn hμ hc hb).neg.congr'
  filter_upwards with i
  have hsub := cutTSupport a r φ i
  have hcp : HasCompactSupport (mean (movePoint n) (law n i) (cut a r φ)) :=
    (isCompact_closedBall a (r+1)).of_isClosed_subset (isClosed_tsupport _) hsub
  rw [← characteristicTest hE]
  exact (hv.2 _ (smooth hi.locallyIntegrable i) hcp (hsub.trans hu)).symm

#print axioms cutIdentity

/-- Extension of the ball formula to all bounded Lipschitz vector
fields at every radius with a variation-null boundary. -/
theorem identityAt [NeZero n] [IsFiniteMeasure μ] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hv : OnRegion s E Ω μ v) (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1)
    (hr : 0 < r) (hu : closedBall a (r+1) ⊆ Ω) (hμ : μ (sphere a r) = 0)
    (hl : LipschitzWith L φ) (hb : ∀ x, ‖φ x‖ ≤ M) :
    let w := charField (ball a r)
    (∫ x in E ∩ ball a r, div s φ x) + (∫ x in E, ⟪φ x,grad s w x⟫) +
      (∫ x in E, correction s w φ x) = -(∫ x in ball a r, ⟪φ x,v x⟫ ∂μ) := by
  let w := charField (ball a r)
  have hi : Integrable w := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have hm : StronglyMeasurable w := stronglyMeasurable_const.indicator measurableSet_ball
  obtain ⟨_,_,hc⟩ := ballJumps (n:=n) hs hs'
  obtain ⟨hT,h₁,h₂,h₃,h₄⟩ := fieldBounds hs hs' hl hb hi hm (hc a r hr).1
  exact ballParts measurableSet_ball s φ μ v
    ⟨ae_restrict_of_ae h₄,h₁.integrableOn,h₂.integrableOn,h₃.integrableOn,
      cutIdentity hE hv hn hu hμ hl.continuous hb hT⟩

#print axioms identityAt

theorem almostAll (μ : Measure (Space n)) [IsFiniteMeasure μ] (a : Space n) :
    ∀ᵐ r : ℝ, μ (sphere a r) = 0 := by
  have hd : Set.PairwiseDisjoint (univ : Set ℝ) (sphere a) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hx'
    exact hij ((mem_sphere.mp hx).symm.trans (mem_sphere.mp hx'))
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=μ)
    (As:=sphere a) (fun _ => isClosed_sphere.measurableSet)
    (fun i j hij => hd (mem_univ i) (mem_univ j) hij)
  rw [ae_iff]
  apply Set.Countable.measure_zero
  exact h.mono fun r hr => pos_iff_ne_zero.mpr hr

#print axioms almostAll

/-- Local finiteness expressed directly by the tests in Definition 4.1. -/
def LocallyFinitePerimeter (s : ℝ) (E : Set (Space n)) : Prop :=
  ∀ Ω : Set (Space n), IsOpen Ω → IsCompact (closure Ω) → BddAbove (perimeterTests s E Ω)

theorem onBall [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (h : LocallyFinitePerimeter s E)
    (a : Space n) (R : ℝ) : ∃ D, RegionPolar s E (ball a R) D := by
  apply (gaussGreen hs hs' hE isOpen_ball).1.mp
  exact h _ isOpen_ball ((isCompact_closedBall a R).of_isClosed_subset
    isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall))

/-- Variation on an open subregion does not depend on the choice
of enclosing set or representing measure. -/
theorem agree {V U : Set (Space n)} {D F : VectorMeasure (Space n) (Space n)}
    (hD : RegionPolar s E Ω D) (hF : RegionPolar s E V F)
    (hU : IsOpen U) (hΩ : U ⊆ Ω) (hV : U ⊆ V) :
    D.variation U = F.variation U := by
  have hd : IsFiniteMeasure D.variation := hD.1
  have hf : IsFiniteMeasure F.variation := hF.1
  have he := (regionMass hD hU hΩ).2.symm.trans (regionMass hF hU hV).2
  unfold Measure.real at he
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    ((congrArg ENNReal.ofReal he).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))

theorem goodRadii [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (h : LocallyFinitePerimeter s E) (a : Space n) :
    ∀ᵐ r : ℝ, ∀ Ω : Set (Space n), closedBall a (r+1) ⊆ Ω →
      ∀ D, RegionPolar s E Ω D → D.variation (sphere a r) = 0 := by
  choose F hF using fun k : ℕ => onBall hs hs' hE h a (k:ℝ)
  have ha (k) : ∀ᵐ r : ℝ, (F k).variation (sphere a r) = 0 := by
    have hi : IsFiniteMeasure (F k).variation := (hF k).1
    exact almostAll _ a
  filter_upwards [ae_all_iff.mpr ha] with r hr
  intro Ω hΩ D hD
  obtain ⟨k,hk⟩ := exists_nat_gt (r+1)
  let U := ball a (r+1)
  have hu : IsOpen U := isOpen_ball
  have hu₁ : U ⊆ Ω := ball_subset_closedBall.trans hΩ
  have hu₂ : U ⊆ ball a (k:ℝ) := ball_subset_ball hk.le
  have he : D.variation U = (F k).variation U := agree hD (hF k) hu hu₁ hu₂
  have he' : D.variation (U \ sphere a r) = (F k).variation (U \ sphere a r) :=
    agree hD (hF k) (hu.sdiff isClosed_sphere) (sdiff_subset.trans hu₁) (sdiff_subset.trans hu₂)
  have hi : IsFiniteMeasure D.variation := hD.1
  have hs' : sphere a r ⊆ U := by
    intro x hx
    rw [mem_sphere] at hx
    apply mem_ball.mpr
    linarith
  have hd := measure_sdiff (μ:=D.variation) (s₁:=U) (s₂:=U \ sphere a r)
    sdiff_subset (hu.sdiff isClosed_sphere).measurableSet.nullMeasurableSet (measure_ne_top _ _)
  rw [sdiff_sdiff_cancel_left hs',he',he,measure_sdiff_null (hr k),tsub_self] at hd
  exact hd

#print axioms goodRadii

-- claim: C10-t5-2@1
/-- Theorem 5.2, (5.2), p. 39. For every center (hence also every
reduced-boundary point), almost every radius works for all compact
Lipschitz tests simultaneously. The derivative is represented on any
enclosing region with a unit collar, whose existence follows from
local finiteness. The formula uses the actual ball indicator, its
fractional gradient and the bilinear nonlocal divergence correction. -/
theorem integrationOnBalls [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (h : LocallyFinitePerimeter s E) (a : Space n) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      (∃ D, RegionPolar s E (ball a (r+2)) D) ∧
      ∀ Ω : Set (Space n), closedBall a (r+1) ⊆ Ω →
      ∀ D, RegionPolar s E Ω D →
      ∀ v, OnRegion s E Ω D.variation v → (∀ᵐ x ∂D.variation, ‖v x‖ = 1) →
      ∀ (φ : Space n → Space n) (L : ℝ≥0), LipschitzWith L φ → HasCompactSupport φ →
        let w := charField (ball a r)
        (∫ x in E ∩ ball a r, div s φ x) + (∫ x in E, ⟪φ x,grad s w x⟫) +
          (∫ x in E, correction s w φ x) = -(∫ x in ball a r, ⟪φ x,v x⟫ ∂D.variation) := by
  filter_upwards [ae_restrict_of_ae (goodRadii hs hs' hE h a),
    ae_restrict_mem measurableSet_Ioi] with r hr hr'
  refine ⟨onBall hs hs' hE h a (r+2),?_⟩
  intro Ω hΩ D hD v hv hn φ L hl hc
  have hi : IsFiniteMeasure D.variation := hD.1
  obtain ⟨M,hM⟩ := ((hc.isCompact_range hl.continuous).image continuous_norm).bddAbove
  exact identityAt hs hs' hE hv hn hr' hΩ (hr Ω hΩ D hD) hl
    (fun x => hM ⟨φ x,⟨x,rfl⟩,rfl⟩)

#print axioms integrationOnBalls

end Balls

end NonLocalLib.Application.C10
