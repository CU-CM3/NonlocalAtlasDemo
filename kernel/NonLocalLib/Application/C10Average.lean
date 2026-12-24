module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10RoundTwoStrict
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Average

variable {n : ℕ}
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [SFinite μ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p : ENNReal} {f : X → E}

/-- An action for averaging: continuous, measure preserving, and
fixing every point at zero parameter. Includes translations and
simultaneous translations in the first coordinate of a product. -/
structure Motion (n : ℕ) {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  move : Space n → X → X
  cont : Continuous (Function.uncurry move)
  mp : ∀ z, MeasurePreserving (move z) μ μ
  zero : ∀ x, move 0 x = x

def movePoint (n : ℕ) : Motion n (volume : Measure (Space n)) where
  move t x := x-t
  cont := continuous_snd.sub continuous_fst
  mp := measurePreserving_sub_right volume
  zero := sub_zero

def moveBase (n : ℕ) : Motion n ((volume : Measure (Space n)).prod (volume : Measure (Space n))) where
  move t p := (p.1-t,p.2)
  cont := (continuous_snd.fst.sub continuous_fst).prodMk continuous_snd.snd
  mp := fun t => (measurePreserving_sub_right volume t).prod (MeasurePreserving.id volume)
  zero := fun p => by simp

variable (A : Motion n μ) (ν : Measure (Space n)) [IsProbabilityMeasure ν]

variable [SecondCountableTopology X]

theorem motionPreserving :
    MeasurePreserving (fun p : X × Space n => A.move p.2 p.1) (μ.prod ν) μ :=
  measurePreserving_snd.comp (((MeasurePreserving.id ν).skew_product
    (g:=A.move) A.cont.measurable (ae_of_all _ fun z => (A.mp z).map_eq)).comp
      Measure.measurePreserving_swap)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem moved (hf : MemLp f p μ) :
    MemLp (fun q : X × Space n => f (A.move q.2 q.1)) p (μ.prod ν) :=
  hf.comp_measurePreserving (motionPreserving A ν)

def mean (A : Motion n μ) (ν : Measure (Space n)) (f : X → E) (x : X) :=
  ∫ z, f (A.move z x) ∂ν

omit [SecondCountableTopology X] [BorelSpace X] [TopologicalSpace X] [CompleteSpace E] in
section

variable {g : X × Space n → E}

omit [NormedSpace ℝ E] in
theorem sectionIntegrable (hp : 1 ≤ p) (ht : p ≠ ⊤) (hg : MemLp g p (μ.prod ν)) :
    ∀ᵐ x ∂μ, Integrable (fun z => g (x,z)) ν := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  filter_upwards [hg.aestronglyMeasurable.prodMk_left,(hg.integrable_norm_rpow hp₀ ht).prod_right_ae]
    with x hx hx'
  exact ((integrable_norm_rpow_iff hx hp₀ ht).mp hx').integrable hp

/-- Jensen and Fubini for a family with finite integrated p-moment. -/
theorem momentBound (hp : 1 ≤ p) (ht : p ≠ ⊤) (hg : MemLp g p (μ.prod ν)) :
    MemLp (fun x => ∫ z, g (x,z) ∂ν) p μ ∧
    (∫ x, ‖∫ z, g (x,z) ∂ν‖ ^ p.toReal ∂μ) ≤
       ∫ z, ∫ x, ‖g (x,z)‖ ^ p.toReal ∂μ ∂ν := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hi := hg.integrable_norm_rpow hp₀ ht
  have hm := hg.aestronglyMeasurable.integral_prod_right'
  have hle : ∀ᵐ x ∂μ, ‖∫ z, g (x,z) ∂ν‖ ^ p.toReal ≤
      ∫ z, ‖g (x,z)‖ ^ p.toReal ∂ν := by
    filter_upwards [sectionIntegrable ν hp ht hg,hi.prod_right_ae] with x hx hx'
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _)
      ENNReal.toReal_nonneg).trans ?_
    exact (convexOn_rpow hpr).map_integral_le
      (Real.continuous_rpow_const ENNReal.toReal_nonneg).continuousOn isClosed_Ici
      (ae_of_all _ fun z => norm_nonneg _) hx.norm hx'
  have hInt : Integrable (fun x => ‖∫ z, g (x,z) ∂ν‖ ^ p.toReal) μ := by
    apply hi.integral_prod_left.mono'
      ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable hm.norm)
    filter_upwards [hle] with x hx
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨(integrable_norm_rpow_iff hm hp₀ ht).mp hInt,?_⟩
  exact (integral_mono_ae hInt hi.integral_prod_left hle).trans_eq
    (integral_integral_swap hi)

#print axioms momentBound

end

omit [CompleteSpace E] in
theorem meanMemLp (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p μ) :
    MemLp (mean A ν f) p μ :=
  (momentBound ν hp ht (moved A ν hf)).1

theorem meanError (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p μ) :
    (∫ x, ‖mean A ν f x - f x‖ ^ p.toReal ∂μ) ≤
      ∫ z, ∫ x, ‖f (A.move z x) - f x‖ ^ p.toReal ∂μ ∂ν := by
  let g := fun q : X × Space n => f (A.move q.2 q.1) - f q.1
  have hg : MemLp g p (μ.prod ν) := (moved A ν hf).sub
    (hf.comp_measurePreserving measurePreserving_fst)
  apply le_trans _ (momentBound ν hp ht hg).2
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [sectionIntegrable ν hp ht (moved A ν hf)] with x hx
  have he : ∫ z, g (x,z) ∂ν = mean A ν f x - f x := by
    unfold g
    rw [integral_sub hx (integrable_const (f x))]
    simp [mean]
  rw [he]

variable [R1Space X] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

omit [SFinite μ] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology X] in
theorem momentContinuous (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p μ) :
    Tendsto (fun z => ∫ x, ‖f (A.move z x) - f x‖ ^ p.toReal ∂μ) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  have hpr := ENNReal.toReal_pos hp₀ ht
  let G : C(Space n,C(X,X)) := (⟨Function.uncurry A.move,A.cont⟩ : C(Space n × X,X)).curry
  let F := hf.toLp f
  let H := fun z => Lp.compMeasurePreserving (A.move z) (A.mp z) F
  have hc : Continuous H := continuous_const.compMeasurePreservingLp (g:=G)
    G.continuous (fun z => A.mp z) ht
  have he (z) : H z =ᵐ[μ] fun x => f (A.move z x) := by
    exact (Lp.coeFn_compMeasurePreserving F (A.mp z)).trans
      ((A.mp z).quasiMeasurePreserving.ae hf.coeFn_toLp)
  have h₀ : H 0 = F := by
    apply Lp.ext
    exact ((he 0).trans (Eventually.of_forall fun x => congrArg f (A.zero x))).trans
      hf.coeFn_toLp.symm
  have hdist (z) : dist (H z) F ^ p.toReal =
      ∫ x, ‖f (A.move z x) - f x‖ ^ p.toReal ∂μ := by
    rw [Lp.dist_def,eLpNorm_congr_ae ((he z).sub hf.coeFn_toLp)]
    have hu : MemLp ((fun x => f (A.move z x)) - f) p μ := (hf.comp_measurePreserving (A.mp z)).sub hf
    rw [hu.eLpNorm_eq_integral_rpow_norm hp₀ ht,ENNReal.toReal_ofReal (by positivity),
      Real.rpow_inv_rpow (by positivity) hpr.ne']
    rfl
  have h := (Real.continuous_rpow_const hpr.le).continuousAt.tendsto.comp
    ((hc.tendsto 0).dist (tendsto_const_nhds (x:=F)))
  simp only [h₀,dist_self,Real.zero_rpow hpr.ne',Function.comp_def] at h
  exact h.congr' (Eventually.of_forall hdist)

#print axioms momentContinuous

def radius (k : ℕ) := 1 / ((k:ℝ) + 1)

def bump (n k : ℕ) : ContDiffBump (0:Space n) where
  rIn := radius k / 2
  rOut := radius k
  rIn_pos := by unfold radius; positivity
  rIn_lt_rOut := half_lt_self (by unfold radius; positivity)

def law (n k : ℕ) : Measure (Space n) :=
  volume.withDensity (fun x => ENNReal.ofReal ((bump n k).normed volume x))

theorem densityIntegrable (n k : ℕ) : Integrable ((bump n k).normed volume) volume :=
  (bump n k).continuous_normed.integrable_of_hasCompactSupport
    (bump n k).hasCompactSupport_normed

instance lawProbability (n k : ℕ) : IsProbabilityMeasure (law n k) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (densityIntegrable n k)
      (ae_of_all _ ((bump n k).nonneg_normed)),
    ContDiffBump.integral_normed, ENNReal.ofReal_one]

theorem inRadius (n k : ℕ) : ∀ᵐ z ∂law n k, z ∈ Metric.ball (0 : Space n) (radius k) := by
  apply (ae_withDensity_iff (ContDiffBump.continuous_normed (bump n k)).measurable.ennreal_ofReal).mpr
  filter_upwards with z hz
  have hm : z ∈ Function.support ((bump n k).normed volume) :=
    fun h => hz (by simp [h])
  rw [ContDiffBump.support_normed_eq] at hm
  exact hm

theorem meanConverges (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p μ) :
    Tendsto (fun k => ∫ x, ‖mean A (law n k) f x - f x‖ ^ p.toReal ∂μ)
      atTop (𝓝 0) := by
  have hc := momentContinuous A hp ht hf
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun k => lt_of_lt_of_le hb
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hc.eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with k hk
  let ν := law n k
  let g := fun q : X × Space n => f (A.move q.2 q.1) - f q.1
  have hg : MemLp g p (μ.prod ν) := (moved A ν hf).sub
    (hf.comp_measurePreserving measurePreserving_fst)
  have hi := (hg.integrable_norm_rpow (zero_lt_one.trans_le hp).ne' ht).integral_prod_right
  apply lt_of_le_of_lt (meanError A ν hp ht hf)
  apply lt_of_le_of_lt _ (half_lt_self he)
  have hle : (∫ z, ∫ x, ‖g (x,z)‖ ^ p.toReal ∂μ ∂ν) ≤ ∫ _z, ε/2 ∂ν := by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [inRadius n k] with z hz
    exact (hd (Metric.ball_subset_ball hk.le hz)).le
  simpa [ν,g] using hle

#print axioms meanConverges

theorem lpConverges (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p μ) :
    Tendsto (fun k => eLpNorm (mean A (law n k) f - f) p μ) atTop (𝓝 0) := by
  have h := meanConverges A hp ht hf
  have h₀ := (zero_lt_one.trans_le hp).ne'
  have ht' := ENNReal.tendsto_ofReal ((Real.continuous_rpow_const
    (inv_nonneg.mpr (ENNReal.toReal_nonneg (a:=p)))).continuousAt.tendsto.comp h)
  simp only [Real.zero_rpow (inv_pos.mpr (ENNReal.toReal_pos h₀ ht)).ne',
    ENNReal.ofReal_zero] at ht'
  refine ht'.congr' (Eventually.of_forall fun k => ?_)
  exact ((meanMemLp A (law n k) hp ht hf).sub hf).eLpNorm_eq_integral_rpow_norm h₀ ht |>.symm

theorem l1Converges (hf : Integrable f μ) :
    Tendsto (fun k => ∫ x, ‖mean A (law n k) f x - f x‖ ∂μ) atTop (𝓝 0) := by
  simpa using meanConverges A le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hf)

variable {g : Space n → E}
open scoped ContDiff

omit [CompleteSpace E] in
/-- The probability average is ordinary convolution with a normalized
smooth bump, with no choice of a measurable representative required. -/
theorem meanEq (g : Space n → E) (k : ℕ) :
    mean (movePoint n) (law n k) g =
      convolution ((bump n k).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x
  unfold mean law convolution
  rw [integral_withDensity_eq_integral_toReal_smul
    (ContDiffBump.continuous_normed (bump n k)).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal ((bump n k).nonneg_normed z)]
  rfl

omit [CompleteSpace E] in
theorem smooth (hg : LocallyIntegrable g volume) (k : ℕ) :
    ContDiff ℝ ∞ (mean (movePoint n) (law n k) g) := by
  rw [meanEq]
  exact (bump n k).hasCompactSupport_normed.contDiff_convolution_left _
    (bump n k).contDiff_normed hg

omit [CompleteSpace E] in
theorem pointwise (hg : LocallyIntegrable g volume) (k : ℕ) (x : Space n) :
    Integrable (fun z => g (x-z)) (law n k) := by
  unfold law
  rw [integrable_withDensity_iff_integrable_smul'
    (ContDiffBump.continuous_normed (bump n k)).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal ((bump n k).nonneg_normed _)]
  exact (bump n k).hasCompactSupport_normed.convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (bump n k).continuous_normed hg x

#print axioms lpConverges
#print axioms smooth
#print axioms pointwise

omit [BorelSpace X] [TopologicalSpace X] [SFinite μ] [NormedSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology X] [R1Space X]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] in
/-- Two successive L¹ approximations using shrinking tolerances. -/
theorem twice {u w : ℕ → X → E}
    (hf : Integrable f μ) (hu : ∀ k, Integrable (u k) μ) (hw : ∀ k, Integrable (w k) μ)
    (h : Tendsto (fun k => ∫ x, ‖u k x - f x‖ ∂μ) atTop (𝓝 0))
    (h' : ∀ k, (∫ x, ‖w k x - u k x‖ ∂μ) ≤ radius k) :
    Tendsto (fun k => ∫ x, ‖w k x - f x‖ ∂μ) atTop (𝓝 0) := by
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat.add h
  rw [zero_add] at h₀
  apply squeeze_zero (fun k => integral_nonneg fun _ => norm_nonneg _) _ h₀
  intro k
  refine le_trans ?_ (add_le_add (h' k) le_rfl)
  refine le_trans ?_ (integral_add ((hw k).sub (hu k)).norm ((hu k).sub hf).norm).le
  apply integral_mono ((hw k).sub hf).norm (((hw k).sub (hu k)).norm.add ((hu k).sub hf).norm)
  intro x
  simpa only [dist_eq_norm,Pi.sub_apply,Pi.add_apply] using dist_triangle (w k x) (u k x) (f x)

end Average

end NonLocalLib.Application.C10
