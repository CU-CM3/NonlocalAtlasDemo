module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10RoundTwo
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

variable {n : ℕ} {s : ℝ}

/-- Smooth cutoffs with the uniform bounds needed in (3.9) and (A.1). -/
structure Cutoffs (n : ℕ) where
  η : ℕ → Space n → ℝ
  L : ℝ≥0
  lip : ∀ i, LipschitzWith L (η i)
  smooth : ∀ i, ContDiff ℝ ∞ (η i)
  compact : ∀ i, HasCompactSupport (η i)
  range : ∀ i x, η i x ∈ Icc 0 1
  limit : ∀ x, Tendsto (fun i => η i x) atTop (𝓝 1)

namespace Cutoffs

/-- Scaled copies of a fixed smooth bump provide the required
family, with a Lipschitz constant independent of the radius. -/
theorem existsCutoffs (n : ℕ) : Nonempty (Cutoffs n) := by
  let b : ContDiffBump (0 : Space n) := ⟨1,2,by norm_num,by norm_num⟩
  let r := fun i : ℕ => ((i:ℝ)+1)⁻¹
  have hr (i) : 0 < r i := by unfold r; positivity
  have hr1 (i) : r i ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hd : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport hd (by simp)
  refine ⟨⟨fun i x => b (r i • x), L, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (hL.dist_le_mul _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (hr i).le,dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr1 i)
  · intro i
    have hs : ContDiff ℝ ∞ (fun x : Space n => r i • x) := by fun_prop
    exact hd.comp hs
  · intro i
    exact b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r i) (hr i).ne')
  · exact fun _ _ => ⟨b.nonneg,b.le_one⟩
  · intro x
    have ht : Tendsto r atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (show Tendsto (fun i : ℕ => (i:ℝ) + 1) atTop atTop from
        tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
    have hx := b.continuous.continuousAt.tendsto.comp (ht.smul (tendsto_const_nhds (x:=x)))
    simpa only [Function.comp_def,zero_smul,b.eventuallyEq_one.eq_of_nhds,Pi.one_apply] using hx

#print axioms existsCutoffs

variable (a : Cutoffs n) {f : Space n → ℝ}

theorem bound (i : ℕ) (x : Space n) : ‖a.η i x‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (a.range i x).1] using (a.range i x).2

theorem integralTimes (hf : Integrable f) (i : ℕ) :
    Integrable (fun x => f x * a.η i x) :=
  hf.mul_bdd (c:=1) (a.lip i).continuous.aestronglyMeasurable (Eventually.of_forall (a.bound i))

theorem l1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space n → E} (hg : Integrable g) :
    Tendsto (fun i => ∫ x, ‖a.η i x • g x - g x‖) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=volume)
    (F:=fun i x => ‖a.η i x • g x - g x‖) (f:=fun _ => (0:ℝ))
    (fun x => 2 * ‖g x‖)
    (fun i => (((a.lip i).continuous.aestronglyMeasurable.smul
      hg.aestronglyMeasurable).sub hg.aestronglyMeasurable).norm)
    (hg.norm.const_mul 2)
    (fun i => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _), two_mul]
      apply (norm_sub_le _ _).trans
      rw [norm_smul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (a.bound i x)) le_rfl)
    (ae_of_all _ fun x => by
      simpa using (((a.limit x).smul (tendsto_const_nhds (x:=g x))).sub
        (tendsto_const_nhds (x:=g x))).norm)
  simpa using h

def envelope (s : ℝ) (z : Space n) :=
  majorant (Module.finrank ℝ (Space n)) 1 s a.L 1 ‖z‖

theorem envelope_le (s : ℝ) (i : ℕ) (x z : Space n) :
    jump s (a.η i) (x,z) ≤ a.envelope s z := by
  simp only [jump, weight, envelope, majorant, one_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  rw [← Real.norm_eq_abs]
  split
  · simpa using (a.lip i).norm_sub_le (x+z) x
  · exact (norm_sub_le _ _).trans
      ((add_le_add (a.bound i _) (a.bound i _)).trans_eq (two_mul _).symm)

def cost (s : ℝ) (f : Space n → ℝ) (i : ℕ) (p : Space n × Space n) :=
  |f p.1| * jump s (a.η i) p

theorem measJump (s : ℝ) (hm : Measurable f) : Measurable (jump s f) := by
  unfold jump weight
  fun_prop

theorem costControl (s : ℝ) (i : ℕ) (p : Space n × Space n) :
    ‖a.cost s f i p‖ ≤ |f p.1| * a.envelope s p.2 := by
  rw [cost, Real.norm_of_nonneg (by unfold jump weight; positivity)]
  exact mul_le_mul_of_nonneg_left (a.envelope_le _ _ _ _) (abs_nonneg _)

variable [NeZero n]

theorem costIntegrable (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hm : Measurable f) (i : ℕ) :
    Integrable (a.cost s f i) (volume.prod volume) := by
  have he : Integrable (a.envelope s) := majorant_integrable hs hs' _ _ _
  apply (hf.abs.mul_prod he).mono'
    (((continuous_abs.measurable.comp (hm.comp measurable_fst)).mul
      (measJump s (a.lip i).continuous.measurable)).aestronglyMeasurable)
  exact ae_of_all _ (a.costControl s i)

theorem costZero (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hm : Measurable f) :
    Tendsto (fun i => ∫ p, a.cost s f i p ∂volume.prod volume) atTop (𝓝 0) := by
  have he : Integrable (a.envelope s) := majorant_integrable hs hs' _ _ _
  have h := tendsto_integral_of_dominated_convergence
    (F:=a.cost s f) (f:=fun _ => (0:ℝ))
    (fun p => |f p.1| * a.envelope s p.2)
    (fun i => (a.costIntegrable hs hs' hf hm i).aestronglyMeasurable)
    (hf.abs.mul_prod he)
    (fun i => ae_of_all _ (a.costControl s i))
    (ae_of_all _ fun p => by
      simpa [cost,jump] using
        ((((a.limit (p.1+p.2)).sub (a.limit p.1)).abs.mul_const
          (weight s p.2)).const_mul |f p.1|))
  simpa using h

-- claim: C10-ta-1@1
/-- Theorem A.1, (A.1), p. 45. For integrable data with integrable
fractional jumps, prove L¹ and Gagliardo convergence of compact
cutoffs. The uniform near/far majorant is integrable on the full
product space. Initial smoothing in W^{s,1} is separate. -/
theorem jumpConvergence (hs : 0 < s) (hs' : s < 1) (hm : Measurable f)
    (hf : Integrable f) (hj : Integrable (jump s f) (volume.prod volume)) :
    Tendsto (fun i => ∫ x, ‖a.η i x * f x - f x‖) atTop (𝓝 0) ∧
    Tendsto (fun i => seminorm s (fun x => a.η i x * f x - f x)) atTop (𝓝 0) := by
  refine ⟨a.l1 hf,?_⟩
  let u := fun i x => a.η i x * f x - f x
  let bound := fun p => jump s f p + |f p.1| * a.envelope s p.2
  have he : Integrable (a.envelope s) := majorant_integrable hs hs' _ _ _
  have hbound : Integrable bound (volume.prod volume) := hj.add (hf.abs.mul_prod he)
  have hd (i : ℕ) (p : Space n × Space n) : ‖jump s (u i) p‖ ≤ bound p := by
    obtain ⟨x,z⟩ := p
    have hη := a.range i (x+z)
    have h1 : |a.η i (x+z) - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [hη.1],by linarith [hη.2]⟩
    have e : u i (x+z) - u i x =
        (a.η i (x+z) - 1) * (f (x+z) - f x) + f x * (a.η i (x+z) - a.η i x) := by
      unfold u
      ring
    have hw : 0 ≤ weight s z := by unfold weight; positivity
    simp only [jump]
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hw)]
    change |u i (x+z) - u i x| * weight s z ≤ |f (x+z) - f x| * weight s z + _
    rw [e]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hw).trans ?_
    rw [add_mul, abs_mul, abs_mul, mul_assoc |f x|]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) h1) hw)
      (mul_le_mul_of_nonneg_left (a.envelope_le s i x z) (abs_nonneg _))
  have hu (x : Space n) : Tendsto (fun i => u i x) atTop (𝓝 0) := by
    simpa [u] using ((a.limit x).mul_const (f x)).sub_const (f x)
  have h := tendsto_integral_of_dominated_convergence
    (F:=fun i => jump s (u i)) (f:=fun _ => (0:ℝ)) bound
    (fun i => (measJump s (((a.lip i).continuous.measurable.mul hm).sub hm)).aestronglyMeasurable)
    hbound (fun i => ae_of_all _ (hd i))
    (ae_of_all _ fun p => by
      simpa [jump] using (((hu (p.1+p.2)).sub (hu p.1)).abs.mul_const (weight s p.2)))
  simpa only [integral_zero,seminorm,u] using h

#print axioms jumpConvergence

def comm (s : ℝ) (f : Space n → ℝ) (i : ℕ) (p : Space n × Space n) :=
  (f p.1 * (a.η i (p.1+p.2) - a.η i p.1)) • kernel (normalization n s) s p.2

def field (s : ℝ) (f : Space n → ℝ) (i : ℕ) (x : Space n) :=
  ∫ z, a.comm s f i (x-z,z)

omit [NeZero n] in
theorem commNorm (hs : 0 < s) (hs' : s < 1) (i : ℕ) (p : Space n × Space n) :
    ‖a.comm s f i p‖ = normalization n s * a.cost s f i p := by
  simp only [comm,cost,jump,norm_smul,Real.norm_eq_abs,abs_mul,
    norm_kernel (normalization_pos n hs hs').le hs]
  ring

theorem commIntegrable (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hm : Measurable f) (i : ℕ) :
    Integrable (a.comm s f i) (volume.prod volume) := by
  have hη := (a.lip i).continuous.measurable
  have hK := measurable_kernel (E:=Space n) (normalization n s) s
  have hme : Measurable (a.comm s f i) :=
    ((hm.comp measurable_fst).mul
      ((hη.comp (measurable_fst.add measurable_snd)).sub
       (hη.comp measurable_fst))).smul (hK.measurable.comp measurable_snd)
  apply ((a.costIntegrable hs hs' hf hm i).const_mul (normalization n s)).mono'
    hme.aestronglyMeasurable
  exact ae_of_all _ fun p => (a.commNorm hs hs' i p).le

theorem shifted (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hm : Measurable f) (i : ℕ) :
    Integrable (fun p : Space n × Space n => a.comm s f i (p.1-p.2,p.2))
      (volume.prod volume) :=
  (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
    (a.commIntegrable hs hs' hf hm i)

theorem fieldZero (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hm : Measurable f) :
    Tendsto (fun i => ∫ x, ‖a.field s f i x‖) atTop (𝓝 0) := by
  have h := (a.costZero hs hs' hf hm).const_mul (normalization n s)
  rw [mul_zero] at h
  apply squeeze_zero (fun i => integral_nonneg fun _ => norm_nonneg _) _ h
  intro i
  have hi := a.shifted hs hs' hf hm i
  apply (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm _)).trans_eq
  rw [integral_integral_swap hi.norm,← integral_const_mul, integral_prod_symm _
    ((a.costIntegrable hs hs' hf hm i).const_mul (normalization n s))]
  apply integral_congr_ae
  filter_upwards with z
  simpa only [a.commNorm hs hs'] using integral_sub_right_eq_self
    (fun x => ‖a.comm s f i (x,z)‖) z

#print axioms fieldZero

theorem traceL1 (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    {φ : Space n → Space n} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) :
    Integrable (fun p : Space n × Space n =>
      f p.1 * trace (kernel (normalization n s) s) φ p.1 p.2) (volume.prod volume) := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  exact test_integrable hf hd.continuous.stronglyMeasurable (measurable_kernel _ _)
    (majorant_integrable hs hs' _ _ _) (majorizes (normalization_pos n hs hs').le hs hl hb)

omit [NeZero n] in
theorem testEntry (i : ℕ) {φ : Space n → Space n} (hb : ∀ x, ‖φ x‖ ≤ 1)
    (x : Space n) : ‖a.η i x • φ x‖ ≤ 1 := by
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (a.bound i x)).trans (hb x)

theorem pairing (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (hm : Measurable f) (i : ℕ)
    {φ : Space n → Space n} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ x, f x * a.η i x * div s φ x) =
      (∫ x, f x * div s (fun y => a.η i y • φ y) x) - ∫ x, ⟪φ x,a.field s f i x⟫ := by
  have hu := traceL1 hs hs' (a.integralTimes hf i) hd hc hb
  have hv := traceL1 hs hs' hf ((a.smooth i).smul hd)
    (show HasCompactSupport (a.η i • φ) from hc.smul_left) (a.testEntry i hb)
  have hi := a.shifted hs hs' hf hm i
  let P := fun x z => ⟪φ x,a.comm s f i (x-z,z)⟫
  have hp : Integrable (Function.uncurry P) (volume.prod volume) := by
    apply hi.norm.mono' (hd.continuous.aestronglyMeasurable.comp_fst.inner hi.1)
    filter_upwards with p
    exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb p.1))
  have he : (∫ x, ⟪φ x,a.field s f i x⟫) = ∫ x, ∫ z, P x z := by
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with x hx
    exact (integral_inner hx (φ x)).symm
  rw [eq_sub_iff_add_eq,he]
  unfold div divergence
  simp only [← integral_const_mul]
  rw [integral_integral_swap hu,integral_integral_swap hp,integral_integral_swap
    (f:=fun x z => f x * trace (kernel (normalization n s) s) (fun y => a.η i y • φ y) x z) hv]
  refine (integral_add hu.integral_prod_right hp.integral_prod_right).symm.trans ?_
  simp only [Function.uncurry]
  apply integral_congr_ae
  filter_upwards [hu.prod_left_ae,hp.prod_left_ae] with z hz hz'
  rw [← integral_add_right_eq_self (fun x => P x z) z]
  refine (integral_add hz (hz'.comp_add_right z)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.uncurry,P,comm,trace,add_sub_cancel_right,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right]
  ring

omit [NeZero n] in
theorem pairedL1 {g : Space n → Space n} (hg : Integrable g)
    {φ : Space n → Space n} (hd : ContDiff ℝ ∞ φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) :
    Integrable (fun x => ⟪φ x,g x⟫) := by
  apply hg.norm.mono' (hd.continuous.aestronglyMeasurable.inner hg.1)
  filter_upwards with x
  exact (norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hb x))

-- claim: C10-t3-8@1
/-- Theorem 3.8, p. 17, strict convergence of the compact cutoff
stage. The exact divergence product identity controls every test by
the original variation plus a common L¹ error tending to zero.
The reverse bound follows from convergence on individual tests.
Initial smooth approximation is separate. -/
theorem cutoffStrict (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (hm : Measurable f) (hb : BddAbove (tests s f)) :
    Tendsto (fun i => ∫ x, ‖f x * a.η i x - f x‖) atTop (𝓝 0) ∧
    (∀ i, BddAbove (tests s (fun x => f x * a.η i x))) ∧
    Tendsto (fun i => sSup (tests s (fun x => f x * a.η i x))) atTop
      (𝓝 (sSup (tests s f))) := by
  have hu (i : ℕ) : ∀ b ∈ tests s (fun x => f x * a.η i x),
      b ≤ sSup (tests s f) + ∫ x, ‖a.field s f i x‖ := by
    rintro b ⟨φ,hd,hc,hbφ,rfl⟩
    rw [a.pairing hs hs' hf hm i hd hc hbφ,sub_eq_add_neg]
    refine add_le_add (le_csSup hb ⟨a.η i • φ,(a.smooth i).smul hd,
      hc.smul_left,a.testEntry i hbφ,rfl⟩) ?_
    have hg : Integrable (a.field s f i) := (a.shifted hs hs' hf hm i).integral_prod_left
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (pairedL1 hg hd hbφ).norm hg.norm ?_)
    intro x
    exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hbφ x))
  have h1 : Tendsto (fun i => ∫ x, ‖f x * a.η i x - f x‖) atTop (𝓝 0) := by
    simpa only [smul_eq_mul,mul_comm] using a.l1 hf
  have hb' (i) : BddAbove (tests s (fun x => f x * a.η i x)) := ⟨_,hu i⟩
  refine ⟨h1,hb',tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b h
    obtain ⟨v, ⟨φ, hd, hc, hφ, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (tests_nonempty s f) h
    have ht := testConvergence hs hs' hd hc hφ hf (a.integralTimes hf) h1
    filter_upwards [ht.eventually (lt_mem_nhds hv)] with i hi
    exact hi.trans_le (le_csSup (hb' i) ⟨φ,hd,hc,hφ,rfl⟩)
  · intro b h
    have ht := (a.fieldZero hs hs' hf hm).const_add (sSup (tests s f))
    rw [add_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds h)] with i hi
    exact lt_of_le_of_lt (csSup_le (tests_nonempty _ _) (hu i)) hi

#print axioms cutoffStrict

/-- Distributional fractional gradient identity on normalized tests. -/
def weak (s : ℝ) (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, ‖φ x‖ ≤ 1) →
    (∫ x, u x * div s φ x) = -(∫ x, ⟪φ x, g x⟫)

-- claim: C10-t3-23@1
/-- Theorem 3.23, p. 25, the compact cutoff stage. Starting with the
distributional fractional gradient on normalized tests, construct the
gradient of each cutoff and prove L¹ convergence of both components.
The new gradient contains the translated commutator field, whose L¹
norm tends to zero by dominated convergence. Initial smoothing
is separate. -/
theorem cutoffWeak (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (hm : Measurable f) {g : Space n → Space n}
    (hg : Integrable g) (hw : weak s f g) :
    ∃ v : ℕ → Space n → Space n,
      (∀ i, Integrable (v i) ∧ weak s (fun x => f x * a.η i x) (v i)) ∧
      Tendsto (fun i => ∫ x, ‖f x * a.η i x - f x‖) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x, ‖v i x - g x‖) atTop (𝓝 0) := by
  let w := fun i x => a.η i x • g x
  have hi (i) : Integrable (w i) := by
    apply hg.norm.mono' ((a.lip i).continuous.aestronglyMeasurable.smul hg.1)
    filter_upwards with x
    change ‖a.η i x • g x‖ ≤ ‖g x‖
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (a.bound i x)
  have hj (i) : Integrable (a.field s f i) := (a.shifted hs hs' hf hm i).integral_prod_left
  refine ⟨fun i x => w i x + a.field s f i x,?_,?_,?_⟩
  · intro i
    refine ⟨(hi i).add (hj i),?_⟩
    intro φ hd hc hb
    rw [a.pairing hs hs' hf hm i hd hc hb,
      hw (fun x => a.η i x • φ x) ((a.smooth i).smul hd)
        (show HasCompactSupport (a.η i • φ) from hc.smul_left) (a.testEntry i hb)]
    simp only [inner_add_right]
    rw [integral_add (pairedL1 (hi i) hd hb) (pairedL1 (hj i) hd hb)]
    simp only [w,real_inner_smul_left,real_inner_smul_right]
    ring
  · simpa only [smul_eq_mul,mul_comm] using a.l1 hf
  · have h := (a.l1 hg).add (a.fieldZero hs hs' hf hm)
    rw [add_zero] at h
    apply squeeze_zero (fun i => integral_nonneg fun _ => norm_nonneg _) _ h
    intro i
    refine le_trans ?_ (integral_add ((hi i).sub hg).norm (hj i).norm).le
    apply integral_mono (((hi i).add (hj i)).sub hg).norm
      (((hi i).sub hg).norm.add (hj i).norm)
    intro x
    simp only [Pi.add_apply,Pi.sub_apply,add_sub_right_comm (w i x) (a.field s f i x)]
    exact norm_add_le _ _

#print axioms cutoffWeak

end Cutoffs

end NonLocalLib.Application.C10
