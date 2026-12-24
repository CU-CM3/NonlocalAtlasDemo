module

public import NonLocalLib.Application.H6Occupation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H6 · paths of the subordinator with infinite Lévy measure

The Laplace representation and the increment transforms suffice to
derive strict increase and divergence on a single conull set. The
clock is modified only off that set to use the deterministic result.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H6Subordinator
open NonLocalLib.Kernel.InverseClock MeasureTheory Set Filter Topology
open NonLocalLib.Application.H6Slope NonLocalLib.Application.H6Occupation
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ → ℝ}
    {φ : ℝ → ℝ} {κ : ℝ} {μ : Measure ℝ} {s t a : ℝ}

structure Process (P : Measure Ω) (U : Ω → ℝ → ℝ) (φ : ℝ → ℝ)
    (κ : ℝ) (μ : Measure ℝ) : Prop where
  start : ∀ ω, U ω 0 = 0
  mono : ∀ ω, MonotoneOn (U ω) (Ici 0)
  right : ∀ ω r, 0 ≤ r → ContinuousWithinAt (U ω) (Ici r) r
  meas : ∀ r ≥ 0, Measurable (fun ω => U ω r)
  drift : 0 ≤ κ
  zero : φ 0 = 0
  infinite : μ (Ioi 0) = ∞
  exponent : ∀ a > 0, ENNReal.ofReal (φ a) = ENNReal.ofReal (κ*a) +
    ∫⁻ x in Ioi 0, ENNReal.ofReal (1 - Real.exp (-a*x)) ∂μ
  increment : ∀ a > 0, ∀ r ≥ 0, ∀ t ≥ 0,
    (∫ ω, Real.exp (-a * (U ω (r+t) - U ω r)) ∂P) = Real.exp (-φ a * t)

def npos (n : ℕ) : ℝ := n + 1

theorem npos_pos (n : ℕ) : 0 < npos n := by unfold npos; positivity

theorem grows : Tendsto npos atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

namespace Process

variable (h : Process P U φ κ μ)
include h

theorem large : Tendsto (fun n => φ (npos n)) atTop atTop := by
  let F (n : ℕ) (x : ℝ) := ENNReal.ofReal (1 - Real.exp (-npos n*x))
  have H : Tendsto (fun n => ∫⁻ x in Ioi 0, F n x ∂μ) atTop
      (𝓝 (∫⁻ _ in Ioi (0:ℝ), (1:ℝ≥0∞) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => by unfold F; fun_prop) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro i j hij
      have hn : npos i ≤ npos j := by unfold npos; gcongr
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hn) (le_of_lt hx))) _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have ht := Real.tendsto_exp_atBot.comp
      (grows.atTop_mul_const_of_neg (neg_neg_of_pos (show 0 < x from hx)))
    simpa only [F,Function.comp_def,mul_neg,neg_mul,sub_zero, ENNReal.ofReal_one]
      using ENNReal.tendsto_ofReal (ht.const_sub 1)
  rw [setLIntegral_const,one_mul,h.infinite] at H
  rw [← ENNReal.tendsto_ofReal_nhds_top]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le H tendsto_const_nhds ?_ (fun _ => le_top)
  intro n
  change _ ≤ ENNReal.ofReal (φ (npos n))
  rw [h.exponent _ (npos_pos n)]
  exact le_add_self

variable [IsProbabilityMeasure P]

omit h in
private theorem rare {A : Set Ω} (hm : MeasurableSet A) (c : ℝ) (hc : 0 < c)
    (F : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (F n) P) (hp : ∀ n ω, 0 ≤ F n ω)
    (hA : ∀ n, ∀ ω ∈ A, c ≤ F n ω)
    (ht : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ω ∉ A := by
  have H : P.real A * c ≤ 0 := by
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
    refine integral_mono ((integrable_const _).indicator hm) (hi n) (fun ω => ?_)
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h]
      exact hA n ω h
    rw [indicator_of_notMem h]
    exact hp n ω
  have hzero := le_antisymm (nonpos_of_mul_nonpos_left H hc) measureReal_nonneg
  simpa only [ae_iff, Classical.not_not,ofPred_mem_eq] using
    (measureReal_eq_zero_iff (measure_ne_top P A)).mp hzero

private theorem integrable_inc (ha : 0 < a) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun ω => Real.exp (-a * (U ω (s+t) - U ω s))) P := by
  refine (integrable_const (1:ℝ)).mono'
    ((measurable_const.mul ((h.meas _ (add_nonneg hs ht)).sub (h.meas _ hs))).exp.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
    (sub_nonneg.mpr (h.mono ω hs (add_nonneg hs ht) (le_add_of_nonneg_right ht)))

theorem strict (hs : 0 ≤ s) (hst : s < t) :
    ∀ᵐ ω ∂P, U ω s < U ω t := by
  have ht := hs.trans hst.le
  let A := {ω | U ω t ≤ U ω s}
  let F (n : ℕ) (ω : Ω) := Real.exp (-npos n * (U ω (s+(t-s))-U ω s))
  have H : ∀ᵐ ω ∂P, ω ∉ A := by
    refine rare (measurableSet_le (h.meas _ ht) (h.meas _ hs)) 1 zero_lt_one F
      (fun n => h.integrable_inc (npos_pos n) hs (sub_nonneg.mpr hst.le))
      (fun _ _ => (Real.exp_pos _).le) (fun n ω hω => ?_) ?_
    · unfold F
      rw [Real.one_le_exp_iff,show s+(t-s) = t by ring]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (npos_pos _).le)
        (sub_nonpos.mpr hω)
    unfold F
    simp_rw [fun n => h.increment _ (npos_pos n) _ hs _ (sub_nonneg.mpr hst.le)]
    have hl := Real.tendsto_exp_atBot.comp
      (h.large.atTop_mul_const_of_neg (neg_neg_of_pos (sub_pos.mpr hst)))
    simpa only [Function.comp_def,mul_neg,neg_mul] using hl
  exact H.mono fun _ hω => lt_of_not_ge hω

theorem rising : ∀ᵐ ω ∂P, StrictMonoOn (U ω) (Ici 0) := by
  have H (p q : ℚ) : ∀ᵐ ω ∂P,
      0 ≤ (p:ℝ) → (p:ℝ) < q → U ω p < U ω q := by
    by_cases hp : 0 ≤ (p:ℝ)
    · by_cases hpq : (p:ℝ) < q
      · exact (h.strict hp hpq).mono fun _ ha _ _ => ha
      exact Eventually.of_forall fun _ _ ha => False.elim (hpq ha)
    exact Eventually.of_forall fun _ ha => False.elim (hp ha)
  filter_upwards [ae_all_iff.mpr (fun p => ae_all_iff.mpr (H p))] with ω hω
  intro x hx y hy hxy
  obtain ⟨p,hp,hpy⟩ := exists_rat_btwn hxy
  obtain ⟨q,hq,hqy⟩ := exists_rat_btwn hpy
  have h₁ : 0 ≤ (p:ℝ) := (show 0 ≤ x from hx).trans hp.le
  exact lt_of_le_of_lt (h.mono ω hx h₁ hp.le)
    ((hω p q h₁ hq).trans_le (h.mono ω (h₁.trans hq.le) hy hqy.le))

theorem unbounded : ∀ᵐ ω ∂P, ∀ t : ℝ, ∃ r > 0, t < U ω r := by
  obtain ⟨i,hi⟩ := (h.large.eventually (eventually_gt_atTop (0:ℝ))).exists
  let a := npos i
  have ha : 0 < a := npos_pos _
  let F (n : ℕ) (ω : Ω) := Real.exp (-a * U ω (npos n))
  have hi' (n : ℕ) : Integrable (F n) P := by
    simpa only [F,zero_add, h.start,sub_zero] using
      h.integrable_inc ha (s := 0) le_rfl (npos_pos n).le
  have hl : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ ω, F n ω ∂P) = Real.exp (-φ a * npos n) := by
      simpa only [F,zero_add,h.start,sub_zero] using
        h.increment _ ha 0 le_rfl _ (npos_pos n).le
    simp_rw [he]
    exact Real.tendsto_exp_atBot.comp (grows.const_mul_atTop_of_neg (neg_neg_of_pos hi))
  have H (k : ℕ) : ∀ᵐ ω ∂P, ¬ ∀ n : ℕ, U ω (npos n) ≤ (k:ℝ) := by
    have hm : MeasurableSet {ω | ∀ n : ℕ, U ω (npos n) ≤ (k:ℝ)} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun n => measurableSet_le
        (h.meas _ (npos_pos n).le) measurable_const
    exact rare hm _ (Real.exp_pos (-a*k)) F hi' (fun _ _ => (Real.exp_pos _).le)
      (fun n ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hω n)
        (neg_nonpos.mpr ha.le))) hl
  filter_upwards [ae_all_iff.mpr H] with ω hω
  intro t
  obtain ⟨k,hk⟩ := exists_nat_gt t
  obtain ⟨n,hn⟩ := not_forall.mp (hω k)
  exact ⟨_,npos_pos n,hk.trans (lt_of_not_ge hn)⟩

theorem regularize :
    ∃ S : Ω → ℝ → ℝ, Clock P S φ ∧ S =ᵐ[P] U := by
  have hg : ∀ᵐ ω ∂P, Path (U ω) := by
    filter_upwards [h.rising,h.unbounded] with ω hr hu
    exact ⟨h.start ω,hr,h.right ω,hu⟩
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  classical
  let S (ω : Ω) : ℝ → ℝ := if ω ∈ N then id else U ω
  have he : S =ᵐ[P] U := by
    have hN' : ∀ᵐ ω ∂P, ω ∉ N := by simpa only [ae_iff,Classical.not_not,ofPred_mem_eq] using hz
    filter_upwards [hN'] with ω hn
    exact ite_eq_right hn
  refine ⟨S,⟨fun ω => ?_,fun r hr => ?_,h.zero,fun a ha r hr => ?_⟩,he⟩
  · by_cases hω : ω ∈ N
    · simp only [S,ite_eq_left hω]
      exact ⟨rfl,strictMono_id.strictMonoOn _,fun _ _ => continuousWithinAt_id,
        fun t => ⟨max t 0+1,by positivity,by simp; linarith [le_max_left t (0:ℝ)]⟩⟩
    simpa only [S,ite_eq_right hω] using (show Path (U ω) from not_not.mp fun ha => hω (hN ha))
  · have H : Measurable (fun ω => if ω ∈ N then r else U ω r) :=
      Measurable.ite hm (measurable_const (a := r)) (h.meas _ hr)
    simpa only [S,ite_apply,id_eq] using H
  have H := h.increment a ha 0 le_rfl r hr
  simp only [zero_add,h.start,sub_zero] at H
  refine (integral_congr_ae ?_).trans H
  filter_upwards [he] with ω hω
  rw [hω]

end Process

variable [IsProbabilityMeasure P] {W E : Type*} [MeasurableSpace W] [MeasurableSpace E]
    {D : Set E} {f : E → ℝ≥0∞} {Y : W → ℝ → E}

theorem survival_event (hY : Measurable (Function.uncurry Y))
    (hD : MeasurableSet D) (hτ : Measurable (fun w => exit D (Y w))) :
    MeasurableSet {p : W × ℝ | p.2 ∈ alive D (Y p.1)} := by
  have he : {p : W × ℝ | p.2 ∈ alive D (Y p.1)} =
      {p | ENNReal.ofReal p.2 ≤ exit D (Y p.1)} ∩ {p | p.2 ≤ 0 ∨ Y p.1 p.2 ∈ D} := by
    ext p
    constructor
    · intro hp
      refine ⟨le_exit hp,?_⟩
      rcases le_or_gt p.2 0 with ht|ht
      · exact Or.inl ht
      exact Or.inr (hp _ ⟨ht,le_rfl⟩)
    rintro ⟨hl,hd⟩ r hr
    rcases hr.2.eq_or_lt with he|he
    · rw [he]
      exact Or.resolve_left hd (hr.1.trans_le hr.2).not_ge
    exact until_exit ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.1.le).mpr he |>.trans_le hl)
      r ⟨hr.1,le_rfl⟩
  rw [he]
  exact (measurableSet_le measurable_snd.ennreal_ofReal (hτ.comp measurable_fst)).inter
    ((measurableSet_le measurable_snd measurable_const).union (hY hD))

-- claim: H6-t3-1@1
/-- Theorem 3.1, PDF p. 12. The extended mean φ′(0) is derived by
discounting the occupation law. The clock has the subordinator Laplace
formula with infinite Lévy measure. The independent state process and
its exit time are measurable. Neither exit times nor the
mean are required to be finite. -/
theorem occupation_identity (h : Process P U φ κ μ) (Q : Measure W) [IsProbabilityMeasure Q]
    (hY : Measurable (Function.uncurry Y))
    (hD : MeasurableSet D) (hτ : Measurable (fun w => exit D (Y w)))
    (hf : Measurable f) :
    Tendsto (fun a => ENNReal.ofReal (φ a / a)) (𝓝[>] 0) (𝓝 (derivative φ)) ∧
    (∫⁻ ω, ENNReal.ofReal (U ω 1) ∂P) = derivative φ ∧
    (∫⁻ p : W × Ω, occupation D (Y p.1 ∘ inverse (U p.2)) f ∂Q.prod P) =
      derivative φ * ∫⁻ w, occupation D (Y w) f ∂Q := by
  obtain ⟨S,hS,he⟩ := h.regularize
  obtain ⟨ht,hm,hb⟩ := stopped_occupation hS Q hY (survival_event hY hD hτ) hf
  refine ⟨ht,(lintegral_congr_ae ?_).trans hm,(lintegral_congr_ae ?_).trans hb⟩
  · filter_upwards [he] with ω hω
    rw [hω]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae he] with p hp
  rw [hp]

#print axioms occupation_identity

end NonLocalLib.Application.H6Subordinator
