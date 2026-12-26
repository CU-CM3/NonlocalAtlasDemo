module

public import NonLocalLib.Application.E6Dissipation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E6 · Finite extinction from the tested equation

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
§9 and Theorem 9.4, PDF pp. 28, 33. Work from any strictly positive
time. Absolute continuity along almost every time line gives the
chain rule for the moment. E6Dissipation supplies the pointwise
differential inequality, which is only needed at almost every time.
A geometric time partition proves extinction without differentiating
a fractional power at zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6ExtinctionFull
open Real MeasureTheory Filter Set Metric Module E12Energy E6Coercivity E6Dissipation
open NonLocalLib.Kernel ImplicitFlow
open scoped ENNReal Topology

variable {p m a b q K σ c : ℝ}

theorem extinction_by_steps {J : ℝ → ℝ} (hq : 0 < q) (hq' : q < 1) (hK : 0 < K)
    (hn : ∀ t, 0 < t → 0 ≤ J t)
    (h : ∀ s t, 0 < s → s < t → K * (t-s) * J t ^ q ≤ J s - J t) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, J t = 0 := by
  have hmono (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) : J t ≤ J s := by
    rcases hst.eq_or_lt with rfl|h'
    · exact le_rfl
    exact sub_nonneg.mp (le_trans (mul_nonneg
      (mul_nonneg hK.le (sub_nonneg.mpr h'.le)) (rpow_nonneg (hn _ (hs.trans h')) _))
      (h s t hs h'))
  let B := J 1
  rcases (hn 1 one_pos).eq_or_lt with h0|h0
  · exact ⟨1,one_pos,fun t ht => le_antisymm ((hmono 1 t one_pos ht).trans_eq h0.symm)
      (hn t (one_pos.trans_le ht))⟩
  have hB : 0 < B := h0
  let a := (2:ℝ)⁻¹
  have ha : 0 < a := by norm_num [a]
  have ha' : a < 1 := by norm_num [a]
  have hp := rpow_pos_of_pos ha q
  let r := a / a^q
  have hr : 0 < r := div_pos ha hp
  have hr' : r < 1 := by
    apply (div_lt_one hp).mpr
    simpa using rpow_lt_rpow_of_exponent_gt ha ha' hq'
  let L := B / (K * (1-r) * B^q * a^q)
  have h1 := sub_pos.mpr hr'
  have hL : 0 < L := by unfold L; positivity
  let t (n : ℕ) := 1 + L * (1-r^n)
  have ht (n : ℕ) : 0 < t n := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hL.le (sub_nonneg.mpr (pow_le_one₀ hr.le hr'.le)))
  have hd (n : ℕ) : t (n+1) - t n = L * (1-r) * r^n := by
    unfold t
    rw [pow_succ]
    ring
  have hb (n : ℕ) :
      K * (t (n+1)-t n) * (B * a^(n+1))^q = B * a^n := by
    rw [hd,pow_succ,mul_rpow hB.le (by positivity),mul_rpow (by positivity) ha.le,
      ← rpow_natCast_mul ha.le,mul_comm (n:ℝ),rpow_mul_natCast ha.le]
    unfold L r
    rw [div_pow]
    have hne : a^q - a ≠ 0 := (sub_pos.mpr ((div_lt_one hp).mp hr')).ne'
    field_simp
  have hJ (n : ℕ) : J (t n) ≤ B * a^n := by
    induction n with
    | zero => simp [t,B]
    | succ n ih =>
      have h2 : 0 < t (n+1) - t n := by rw [hd]; positivity
      have h3 := h (t n) (t (n+1)) (ht n) (sub_pos.mp h2)
      by_contra! hh
      have h4 := mul_lt_mul_of_pos_left (rpow_lt_rpow (by positivity) hh hq)
        (mul_pos hK h2)
      rw [hb n] at h4
      linarith only [h3,h4,ih,hn (t (n+1)) (ht _)]
  refine ⟨1+L,by positivity,?_⟩
  intro T hT
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').const_mul B
  rw [mul_zero] at hl
  apply le_antisymm _ (hn T (by linarith only [hT,hL]))
  refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
  have ht' : t n ≤ T := by
    apply le_trans _ hT
    exact add_le_add_right (mul_le_of_le_one_right hL.le
      (sub_le_self _ (pow_nonneg hr.le _))) _
  exact (hmono _ _ (ht n) ht').trans (hJ n)

theorem scalar_chain (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t|^p) (p * pressure (p-1) x) x := by
  have ha := sub_pos.mpr hp
  have he : |x|^(p-2)*x = pressure (p-1) x := by
    rcases lt_trichotomy 0 x with h|h|h
    · rw [pos_pressure ha h.le,abs_of_pos h,← rpow_add_one h.ne',show p-2+1=p-1 by ring]
    · rw [← h,pressure_zero,mul_zero]
    · rw [neg_pressure ha h.le,abs_of_neg h,show p-1=p-2+1 by ring,
        rpow_add_one (neg_pos.mpr h).ne',mul_neg,neg_neg]
  simpa only [← he, mul_assoc] using hasDerivAt_abs_rpow x hp

theorem scalar_integral (hp : 1 < p) {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hab : a ≤ b) :
    |f b|^p - |f a|^p = ∫ t in Ioc a b, p * (deriv f t * pressure (p-1) (f t)) := by
  have hp' := zero_lt_one.trans hp
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf.continuousOn
  let S := {x : ℝ | |x| ≤ M}
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM a left_mem_uIcc)
  have h1 : 0 ≤ p * M^(p-1) := by positivity
  have hL : LipschitzOnWith (Real.toNNReal (p*M^(p-1))) (fun x : ℝ => |x|^p) S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ h1]
    exact (power_gap hp (abs_nonneg x) (abs_nonneg y) hx hy).trans
      (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) h1)
  have ht := hL.comp_absolutelyContinuousOnInterval (g := f)
    (fun x hx => by simpa only [mem_ofPred_eq,S,Real.norm_eq_abs] using hM x hx) hf
  have he := ht.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab] at he
  refine he.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt,ae_restrict_mem measurableSet_Ioc]
    with t ht' hmem
  have ht0 : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hmem
  rw [((scalar_chain hp (f t)).comp t (ht' ht0).hasDerivAt).deriv]
  ring

theorem moment_estimate {J D : ℝ → ℝ} (hq : 0 < q) (hK : 0 < K)
    (hn : ∀ t, 0 < t → 0 ≤ J t)
    (h : ∀ s t, 0 < s → s < t →
      Integrable D (volume.restrict (Ioc s t)) ∧ J t - J s = ∫ r in Ioc s t, D r)
    (hd : ∀ s t, 0 < s → s < t →
      ∀ᵐ r ∂volume.restrict (Ioc s t), D r ≤ -(K * J r ^ q))
    (ha : 0 < a) (hb : a < b) : K * (b-a) * J b ^ q ≤ J a - J b := by
  have hmono (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) : J t ≤ J s := by
    rcases hst.eq_or_lt with rfl|h'
    · exact le_rfl
    rw [← sub_nonpos,(h s t hs h').2]
    apply integral_nonpos_of_ae
    filter_upwards [hd s t hs h',ae_restrict_mem measurableSet_Ioc] with r hr hm
    exact hr.trans (neg_nonpos.mpr (mul_nonneg hK.le (rpow_nonneg (hn r (hs.trans hm.1)) q)))
  have hi := h a b ha hb
  have he : (∫ r in Ioc a b, D r) ≤ ∫ _ in Ioc a b, -(K * J b ^ q) := by
    apply integral_mono_ae hi.1 (integrable_const _)
    filter_upwards [hd a b ha hb,ae_restrict_mem measurableSet_Ioc] with r hr hm
    have h0 := ha.trans hm.1
    exact hr.trans (neg_le_neg (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (hn _ (ha.trans hb)) (hmono _ _ h0 hm.2) hq.le) hK.le))
  rw [← hi.2,setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hb.le),smul_eq_mul] at he
  linarith only [he]

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {u : ℝ → E → ℝ}

def speed (u : ℝ → E → ℝ) (z : E × ℝ) := deriv (fun t => u t z.1) z.2

def curve (u : ℝ → E → ℝ) (z : E × ℝ) := u z.2 z.1

def derivative (μ : Measure E) (p : ℝ) (u : ℝ → E → ℝ) (t : ℝ) :=
  slope μ p (u t) (fun x => speed u (x,t))

abbrev slab (μ : Measure E) (a b : ℝ) := μ.prod (volume.restrict (Ioc a b))

structure Strip (μ : Measure E) (a b : ℝ) (u : ℝ → E → ℝ) : Prop where
  ac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => u t x) a b
  rate : Integrable (speed u) (slab μ a b)
  bound : ∃ B : ℝ, ∀ᵐ z ∂slab μ a b, |curve u z| ≤ B

theorem integrate [SFinite μ] (hp : 1 < p) (hab : a < b)
    (hm : Measurable (curve u)) (hs : Strip μ a b u)
    (hi : Integrable (fun x => |u a x|^p) μ) (hj : Integrable (fun x => |u b x|^p) μ) :
    Integrable (derivative μ p u) (volume.restrict (Ioc a b)) ∧
    powerMass μ p (u b) - powerMass μ p (u a) = ∫ t in Ioc a b, derivative μ p u t := by
  obtain ⟨B,hB⟩ := hs.bound
  let g := fun z => speed u z * pressure (p-1) (curve u z)
  have hp' := sub_pos.mpr hp
  have h : Integrable g (slab μ a b) := by
    have hm' : Measurable (fun z => pressure (p-1) (curve u z)) := by
      unfold pressure
      fun_prop
    refine hs.rate.mul_bdd (c := B^(p-1)) hm'.aestronglyMeasurable ?_
    filter_upwards [hB] with z hz
    rw [Real.norm_eq_abs,size hp']
    exact rpow_le_rpow (abs_nonneg _) hz hp'.le
  refine ⟨h.integral_prod_right.const_mul p,?_⟩
  have he : (∫ t in Ioc a b, derivative μ p u t) =
      ∫ z, p * g z ∂slab μ a b := by
    rw [integral_const_mul,integral_prod_symm _ h]
    exact integral_const_mul p _
  rw [he,integral_prod _ (h.const_mul p),powerMass,powerMass,← integral_sub hj hi]
  apply integral_congr_ae
  filter_upwards [hs.ac] with x hx
  exact scalar_integral hp hx hab.le

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [Nontrivial E] [μ.IsAddHaarMeasure]

/-- Concrete positive-time representatives. The energy identity uses
the whole-space difference form. It is tested against bounded L²
energy functions. No moment decay inequality is part of this input. -/
structure Solution (μ : Measure E) (σ m c p : ℝ) (u : ℝ → E → ℝ) : Prop where
  measurable : Measurable (curve u)
  finite : ∀ t > 0, Integrable (fun x => |u t x|^p) μ
  regular : ∀ a b, 0 < a → a < b → Strip μ a b u
  equation : ∀ᵐ t ∂volume, 0 < t → Equation μ σ m c (u t) (fun x => speed u (x,t))

-- archived version: E6-t9-4@2
/-- Extinction in the range of Theorem 9.4 for the above realization
of the strong equation. In particular no higher regularity at zero,
initial moment derivative or persistence after extinction is assumed. -/
theorem extinction (hσ : 0 < σ) (hσ' : σ < min 2 (finrank ℝ E:ℝ))
    (hm : 0 < m) (hm' : m < ((finrank ℝ E:ℝ)-σ)/(finrank ℝ E:ℝ))
    (hc : 0 < c) (hp : p = (1-m)*(finrank ℝ E:ℝ)/σ)
    (h : Solution μ σ m c p u) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, u t =ᵐ[μ] 0 := by
  have hn := (lt_min_iff.mp hσ').2
  have hn' := hσ.trans hn
  have hp' : 1 < p := by
    rw [hp,lt_div_iff₀ hσ]
    linarith only [(lt_div_iff₀ hn').mp hm']
  let J := fun t => powerMass μ p (u t)
  let D := derivative μ p u
  let q := 1 - σ/(finrank ℝ E:ℝ)
  let K := strength μ m σ p c
  have hK : 0 < K := strength_pos μ σ hm hp' hc
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hn').mpr hn)
  have hq' : q < 1 := sub_lt_self _ (div_pos hσ hn')
  have hj (t : ℝ) (_ : 0 < t) : 0 ≤ J t :=
    integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _
  have hD (a b : ℝ) (ha : 0 < a) (hb : a < b) :
      Integrable D (volume.restrict (Ioc a b)) ∧ J b - J a = ∫ t in Ioc a b, D t :=
    integrate hp' hb h.measurable (h.regular a b ha hb) (h.finite a ha) (h.finite b (ha.trans hb))
  have hd (a b : ℝ) (ha : 0 < a) (_ : a < b) :
      ∀ᵐ t ∂volume.restrict (Ioc a b), D t ≤ -(K * J t ^ q) := by
    filter_upwards [ae_restrict_of_ae h.equation,ae_restrict_mem measurableSet_Ioc] with t ht hs
    have ht' := ha.trans hs.1
    exact (ht ht').dissipate hm hc hσ hn hp' hp (h.finite t ht')
  obtain ⟨T,hT,h0⟩ := extinction_by_steps hq hq' hK hj
    (fun _ _ => moment_estimate hq hK hj hD hd)
  refine ⟨T,hT,?_⟩
  intro t ht
  have he := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x =>
    rpow_nonneg (abs_nonneg _) _) (h.finite t (hT.trans_le ht))).mp (h0 t ht)
  filter_upwards [he] with x hx
  exact abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg _) (zero_lt_one.trans hp').ne').mp hx)

#print axioms extinction

end NonLocalLib.Application.E6ExtinctionFull
