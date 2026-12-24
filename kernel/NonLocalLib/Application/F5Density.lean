module

public import NonLocalLib.Application.F5RoundTwo
public import NonLocalLib.Application.F7Critical
public import NonLocalLib.Kernel.Fractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5 · Density of a variational phase

Caffarelli, Roquejoffre and Savin, arXiv:0905.1183v1, Theorem 4.1.
The endpoint fractional Sobolev estimate is applied to an indicator.
Integrating over radii directly counts the length of the interval of
radii separating two points and yields the dyadic recurrence.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5Density
open MeasureTheory NonLocalLib.Application.F5 NonLocalLib.Application.F7Critical Filter Topology Set Metric
open scoped ENNReal

variable {n : ℕ} [NeZero n] {Ω A B E F : Set (Space n)} {s R l t : ℝ}

local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol

def directed (s : ℝ) (A B : Set (Space n)) (z : Space n × Space n) :=
  {w : Space n × Space n | w.1 ∈ A ∧ w.2 ∈ B}.indicator
    (fun w => ENNReal.ofReal (‖w.1 - w.2‖ ^ (-(n : ℝ) - s))) z

def interaction (s : ℝ) (A B : Set (Space n)) := ∫⁻ z, directed s A B z ∂π₂

/-- Formula (2.2), required for every measurable deletion. -/
def Subsolution (s : ℝ) (Ω E : Set (Space n)) :=
  ∀ A : Set (Space n), MeasurableSet A → A ⊆ E ∩ Ω →
    interaction s A Eᶜ ≤ interaction s A (E \ A)

/-- The representative convention immediately above Theorem 4.1. -/
def Boundary (x : Space n) (E : Set (Space n)) :=
  ∀ r : ℝ, 0 < r → 0 < vol (E ∩ ball x r) ∧ 0 < vol (Eᶜ ∩ ball x r)

/-- Finite-energy minimizer against all sets with the same exterior. -/
def Minimal (s : ℝ) (Ω E : Set (Space n)) :=
  perimeter s Ω E ≠ ∞ ∧ IsMinOn (perimeter s Ω) (admissible Ω E) E

omit [NeZero n] in
private theorem dmeas (s : ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Measurable (directed s A B) := by
  apply Measurable.indicator
  · fun_prop
  exact (ha.preimage measurable_fst).inter (hb.preimage measurable_snd)

omit [NeZero n] in
private theorem swap (s : ℝ) (A B : Set (Space n)) :
    interaction s A B = interaction s B A := by
  classical
  unfold interaction
  rw [← lintegral_prod_swap (directed s B A)]
  refine lintegral_congr fun z => ?_
  simp [directed, indicator, and_comm, norm_sub_rev z.2 z.1]

omit [NeZero n] in
private theorem minimal_subsolution (ho : MeasurableSet Ω) (he : MeasurableSet E)
    (hm : Minimal s Ω E) : Subsolution s Ω E := by
  classical
  intro A ha hsub
  have hG : E \ A ∈ admissible Ω E := by
    refine ⟨he.diff ha, fun x hx => ?_⟩
    exact ⟨fun h => h.1, fun h => ⟨h, fun j => hx (hsub j).2⟩⟩
  rw [swap s A (E \ A)]
  apply ENNReal.le_of_add_le_add_left hm.1
  refine (add_le_add (hm.2 hG) le_rfl).trans ?_
  unfold perimeter interaction
  rw [← lintegral_add_left (pairMeasurable s ho hG.1),
    ← lintegral_add_left (pairMeasurable s ho he)]
  refine lintegral_mono fun z => ?_
  have h1 : z.1 ∈ A → z.1 ∈ E ∧ z.1 ∈ Ω := fun h => hsub h
  have h2 : z.2 ∈ A → z.2 ∈ E ∧ z.2 ∈ Ω := fun h => hsub h
  by_cases hx : z.1 ∈ A
  · simp [pairs, directed, indicator, hx, (h1 hx).1, (h1 hx).2]
  by_cases hy : z.2 ∈ A
  · simp [pairs, directed, indicator, hx, hy, (h2 hy).1, (h2 hy).2]
  simp [pairs, directed, indicator, hx, hy]

omit [NeZero n] in
private theorem complement (s : ℝ) (Ω E : Set (Space n)) :
    perimeter s Ω Eᶜ = perimeter s Ω E := by
  classical
  unfold perimeter
  rw [← lintegral_prod_swap (pairs s Ω E)]
  refine lintegral_congr fun z => ?_
  simp [pairs, indicator, and_left_comm, or_comm, norm_sub_rev z.2 z.1]

omit [NeZero n] in
private theorem minimal_compl (hm : Minimal s Ω E) : Minimal s Ω Eᶜ := by
  refine ⟨by rw [complement]; exact hm.1, ?_⟩
  intro G hg
  change perimeter s Ω Eᶜ ≤ perimeter s Ω G
  rw [complement, ← complement s Ω G]
  apply hm.2
  refine ⟨hg.1.compl, fun x hx => ?_⟩
  simp [hg.2 x hx]

omit [NeZero n] in
private theorem interaction_bound (he : MeasurableSet E) (hb : MeasurableSet B)
    (sub : Subsolution s Ω E) (inc : E ∩ B ⊆ Ω) :
    interaction s (E ∩ B) (E ∩ B)ᶜ ≤ 2 * interaction s (E ∩ B) Bᶜ := by
  classical
  have h := sub _ (he.inter hb) (fun _ hx => ⟨hx.1, inc hx⟩)
  have h₁ : interaction s (E ∩ B) (E ∩ B)ᶜ ≤
      interaction s (E ∩ B) Eᶜ + interaction s (E ∩ B) Bᶜ := by
    unfold interaction
    rw [← lintegral_add_left (dmeas s (he.inter hb) he.compl)]
    refine lintegral_mono fun z => ?_
    by_cases hx : z.1 ∈ E ∩ B <;> by_cases hy : z.2 ∈ E <;> by_cases hz : z.2 ∈ B <;>
      simp only [directed, indicator, mem_ofPred_eq, mem_compl_iff, hx] <;> simp [hy,hz]
  rw [two_mul]
  refine h₁.trans (add_le_add (h.trans ?_) le_rfl)
  refine lintegral_mono fun z => ?_
  by_cases hx : z.1 ∈ E ∩ B <;> by_cases hy : z.2 ∈ E <;> by_cases hz : z.2 ∈ B <;>
    simp only [directed, indicator, mem_ofPred_eq, hx] <;> simp [hy,hz]

def exponent (n : ℕ) (s : ℝ) := ((n:ℝ)-s)/n
def coefficient (n : ℕ) (s : ℝ) :=
  constant (volume : Measure (Space n)) s 1 (n / ((n:ℝ)-s))

omit [NeZero n] in
private theorem mass (ha : MeasurableSet A) {q : ℝ} (hq : 0 < q) :
    NonLocalLib.Application.F7.lpMoment vol (A.indicator (fun _ => (1:ℝ))) q = vol A := by
  classical
  unfold NonLocalLib.Application.F7.lpMoment
  rw [← one_mul (vol A), ← lintegral_indicator_const ha]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A <;> simp [hx, ENNReal.zero_rpow_of_pos hq]

omit [NeZero n] in
private theorem indicator_energy (ha : MeasurableSet A) :
    energy vol (A.indicator (fun _ => (1:ℝ))) s 1 = 2 * interaction s A Aᶜ := by
  classical
  have hd : dim (Space n) = (n:ℝ) := by simp [dim, Space]
  let f := A.indicator (fun _ => (1:ℝ))
  have he (x y : Space n) : row f s 1 x y =
      directed s A Aᶜ (x,y) + directed s Aᶜ A (x,y) := by
    have hpow : ‖x-y‖ ^ (-(n:ℝ) - s) = (‖x-y‖ ^ ((n:ℝ)+s))⁻¹ := by
      rw [show -(n:ℝ)-s = -((n:ℝ)+s) by ring, Real.rpow_neg (norm_nonneg _)]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp [row, f, directed, indicator, hx, hy, hd, dist_eq_norm, one_div, hpow]
  have h := dmeas s ha ha.compl
  have h' := dmeas s ha.compl ha
  rw [two_mul, swap s A Aᶜ]
  nth_rw 1 [swap s Aᶜ A]
  rw [interaction, interaction, ← lintegral_add_left h,
    lintegral_prod (fun z => directed s A Aᶜ z + directed s Aᶜ A z) (h.add h').aemeasurable]
  exact lintegral_congr fun x => lintegral_congr fun y => he x y

private theorem sobolev (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (sub : Subsolution s Ω E) (x : Space n) (t : ℝ) (inc : E ∩ ball x t ⊆ Ω) :
    vol (E ∩ ball x t) ^ exponent n s ≤
      ENNReal.ofReal (coefficient n s) * 4 * interaction s (E ∩ ball x t) (ball x t)ᶜ := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hd : dim (Space n) = (n:ℝ) := by simp [dim, Space]
  let q := (n:ℝ)/(n-s)
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq' : 1/q = exponent n s := by rw [one_div]; exact inv_div _ _
  have ha := he.inter (measurableSet_ball (x := x) (ε := t))
  have hf : vol (E ∩ ball x t) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  have h := critical (μ := vol) (p := 1) (q := q) hs zero_lt_one
    (by rw [hd]; linarith) (by simp [q, hd])
    ((measurable_const (a := (1:ℝ))).indicator ha) (.inr (by rw [mass ha zero_lt_one]; exact hf))
  rw [mass ha hq, hq', indicator_energy ha] at h
  refine h.trans ?_
  apply le_trans (mul_le_mul_right
    (mul_le_mul_right (interaction_bound he measurableSet_ball sub inc) _) _)
  change ENNReal.ofReal (coefficient n s) * (2 * (2 * _)) ≤ _
  rw [← mul_assoc (2:ℝ≥0∞), show (2:ℝ≥0∞)*2 = 4 by norm_num, mul_assoc]

def capped (s R : ℝ) (z : Space n) :=
  ENNReal.ofReal (min ‖z‖ R * ‖z‖ ^ (-(n:ℝ)-s))

def kernelMass (n : ℕ) (s : ℝ) :=
  ∫⁻ z : Space n, capped s 1 z

private theorem finite_mass (n : ℕ) [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    kernelMass n s ≠ ∞ := by
  have h := NonLocalLib.Kernel.Fractional.majorant_integrable
    (E := Space n) (μ := (volume : Measure (Space n))) hs hs' 1 1 (1/2)
  have hn : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [hn] at h
  refine ne_top_of_le_ne_top h.hasFiniteIntegral.ne (lintegral_mono fun z => ?_)
  change capped s 1 z ≤ ‖NonLocalLib.Kernel.Fractional.majorant n 1 s 1 (1/2) ‖z‖‖ₑ
  rw [NonLocalLib.Kernel.Fractional.majorant, one_mul, capped]
  split
  next hz =>
    rw [one_mul, min_eq_left hz, Real.eNorm_eq_ofReal (by positivity)]
  next hz =>
    rw [show (2:ℝ)*(1/2) = 1 by norm_num, min_eq_right (le_of_not_ge hz),
      Real.eNorm_eq_ofReal (by positivity), one_mul, one_mul]

omit [NeZero n] in
private theorem scale (n : ℕ) (s : ℝ) (hR : 0 < R) :
    (∫⁻ z : Space n, capped s R z) = ENNReal.ofReal (R ^ (1-s)) * kernelMass n s := by
  have hi : 0 < R⁻¹ := inv_pos.mpr hR
  have he (z : Space n) : capped s R z = ENNReal.ofReal (R ^ (1-(n:ℝ)-s)) *
      capped s 1 (R⁻¹ • z) := by
    unfold capped
    rw [norm_smul, Real.norm_of_nonneg hi.le,
      show min (R⁻¹ * ‖z‖) 1 = R⁻¹ * min ‖z‖ R by
        rw [mul_min_of_nonneg _ _ hi.le, inv_mul_cancel₀ hR.ne'],
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hi.le (norm_nonneg _),
      Real.inv_rpow hR.le, show 1-(n:ℝ)-s = 1+(-(n:ℝ)-s) by ring, Real.rpow_add hR,
      Real.rpow_one]
    have hp := Real.rpow_pos_of_pos hR (-(n:ℝ)-s)
    field_simp
  have hc : Measurable (capped s 1 : Space n → ℝ≥0∞) := by unfold capped; fun_prop
  have hg : Measurable (fun z : Space n => R⁻¹ • z) := by fun_prop
  rw [lintegral_congr he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map hc hg, (volume : Measure (Space n)).map_addHaar_smul hi.ne', lintegral_smul_measure, smul_eq_mul,
    show Module.finrank ℝ (Space n) = n by simp [Space], inv_pow, inv_inv,
    abs_of_pos (pow_pos hR _), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_add hR, show 1-(n:ℝ)-s+n = 1-s by ring, kernelMass]

omit [NeZero n] in
private theorem one_pair (s : ℝ) (hl : 0 ≤ l) (ht : t ≤ R)
    (E : Set (Space n)) (x : Space n) (z : Space n × Space n) :
    (∫⁻ r in Ioc l t, directed s (E ∩ ball x r) (ball x r)ᶜ z) ≤
      (E ∩ ball x t).indicator (fun _ => capped s R (z.1-z.2)) z.1 := by
  classical
  let D := fun r : ℝ => directed s (E ∩ ball x r) (ball x r)ᶜ z
  let S := Ioc l t ∩ Ioc (dist z.1 x) (dist z.2 x)
  let w := ENNReal.ofReal (‖z.1-z.2‖ ^ (-(n:ℝ)-s))
  have hmeas : MeasurableSet S := measurableSet_Ioc.inter measurableSet_Ioc
  by_cases hz : z.1 ∈ E ∩ ball x t
  · rw [indicator_of_mem hz, ← lintegral_indicator measurableSet_Ioc]
    have he : (Ioc l t).indicator D = S.indicator (fun _ => w) := by
      funext r
      have hm := hz.1
      simp [S, D, w, directed, indicator, mem_ball, hm, not_lt]
      split_ifs <;> simp_all
    change (∫⁻ r, (Ioc l t).indicator D r) ≤ _
    rw [he, lintegral_indicator_const hmeas, capped, ENNReal.ofReal_mul
      (le_min (norm_nonneg _) (by
        have h : dist z.1 x < t := mem_ball.mp hz.2
        exact (dist_nonneg.trans h.le).trans ht)), mul_comm]
    apply mul_le_mul_left
    rw [show ENNReal.ofReal (min ‖z.1-z.2‖ R) =
      min (ENNReal.ofReal ‖z.1-z.2‖) (ENNReal.ofReal R) by
        exact (ENNReal.ofReal_mono.map_min)]
    apply le_min
    · refine (measure_mono inter_subset_right).trans ?_
      rw [Real.volume_Ioc, ← dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (by linarith only [dist_triangle_left z.2 x z.1])
    refine (measure_mono inter_subset_left).trans ?_
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [indicator_of_notMem hz]
  apply nonpos_iff_eq_zero.mpr
  refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans lintegral_zero_fun
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h : z.1 ∉ E ∩ ball x r :=
    fun h' => hz ⟨h'.1, ball_subset_ball hr.2 h'.2⟩
  exact indicator_of_notMem (show z ∉ {w : Space n × Space n |
    w.1 ∈ E ∩ ball x r ∧ w.2 ∈ (ball x r)ᶜ} from fun j => h j.1) _

omit [NeZero n] in
private theorem integrated (s : ℝ) (hl : 0 ≤ l) (ht : t ≤ R) (hR : 0 < R)
    (he : MeasurableSet E) (x : Space n) :
    (∫⁻ r in Ioc l t, interaction s (E ∩ ball x r) (ball x r)ᶜ) ≤
      ENNReal.ofReal (R ^ (1-s)) * kernelMass n s * vol (E ∩ ball x t) := by
  classical
  let D := fun r : ℝ => directed s (E ∩ ball x r) (ball x r)ᶜ
  have hm : Measurable (Function.uncurry D) := by
    change Measurable ({p : ℝ × Space n × Space n |
      p.2.1 ∈ E ∩ ball x p.1 ∧ p.2.2 ∈ (ball x p.1)ᶜ}.indicator
      (fun p => ENNReal.ofReal (‖p.2.1 - p.2.2‖ ^ (-(n:ℝ)-s))))
    apply Measurable.indicator
    · fun_prop
    exact ((he.preimage measurable_snd.fst).inter
      (measurableSet_lt (measurable_snd.fst.dist measurable_const) measurable_fst)).inter
      (measurableSet_lt (measurable_snd.snd.dist measurable_const) measurable_fst).compl
  let S := E ∩ ball x t
  have hs : MeasurableSet S := he.inter measurableSet_ball
  let f := fun z : Space n × Space n => S.indicator (fun _ => capped s R (z.1-z.2)) z.1
  have hf : Measurable f := by
    change Measurable ((Prod.fst ⁻¹' S).indicator
      (fun z : Space n × Space n => capped s R (z.1-z.2)))
    apply Measurable.indicator _ (hs.preimage measurable_fst)
    unfold capped
    fun_prop
  unfold interaction
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine (lintegral_mono (μ := π₂) (one_pair s hl ht E x)).trans ?_
  change (∫⁻ z, f z ∂π₂) ≤ _
  rw [lintegral_prod f hf.aemeasurable, ← scale n s hR, ← lintegral_indicator_const hs]
  refine lintegral_mono fun a => ?_
  by_cases ha : a ∈ S
  · simp only [f, indicator_of_mem ha]
    rw [← lintegral_add_left_eq_self (fun y => capped s R (a-y)) a]
    simp [capped]
  simp [f, ha]

private theorem iteration (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (sub : Subsolution s Ω E)
    (x : Space n) (inc : E ∩ ball x R ⊆ Ω)
    (hR : 0 < R) (hl : 0 ≤ l) (hlt : l ≤ t) (ht : t ≤ R) :
    (vol).real (E ∩ ball x l) ^ exponent n s * (t-l) ≤
      coefficient n s * 4 * (R^(1-s) * (kernelMass n s).toReal *
        (vol).real (E ∩ ball x t)) := by
  let C := ENNReal.ofReal (coefficient n s) * 4
  have hc : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hex : 0 ≤ exponent n s := div_nonneg (by linarith) (by positivity)
  have hu : vol (E ∩ ball x l) ^ exponent n s * ENNReal.ofReal (t-l) ≤
      C * (ENNReal.ofReal (R ^ (1-s)) * kernelMass n s * vol (E ∩ ball x t)) := by
    refine le_trans ?_ (mul_le_mul_right (integrated s hl ht hR he x) C)
    rw [← Real.volume_Ioc, ← setLIntegral_const, ← lintegral_const_mul' _ _ hc]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have h : E ∩ ball x r ⊆ Ω :=
      fun _ j => inc ⟨j.1,ball_subset_ball (hr.2.trans ht) j.2⟩
    have h' : E ∩ ball x l ⊆ E ∩ ball x r :=
      fun _ j => ⟨j.1,ball_subset_ball hr.1.le j.2⟩
    exact (ENNReal.rpow_le_rpow (measure_mono h') hex).trans (sobolev hs hs' he sub x r h)
  have hfin : vol (E ∩ ball x t) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_mass n hs hs')) hfin)) hu
  have hv : 0 < (vol).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos vol _ one_pos).ne' measure_ball_lt_top.ne
  have hp : 0 ≤ coefficient n s := by unfold coefficient constant; positivity
  simpa only [C, Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlt), ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _), ENNReal.toReal_ofNat] using h

private theorem rescale (s : ℝ) (hR : 0 < R) {a b d L : ℝ} (ha : 0 ≤ a)
    (hd : 0 < d)
    (h : a ^ exponent n s * (R/(2*d)) ≤ L * R ^ (1-s) * b) :
    (a / R ^ n) ^ exponent n s ≤ d * (2*L) * (b / R^n) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : (R^n) ^ exponent n s = R^n * R^(-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, exponent, mul_div_cancel₀ _ hn,
      sub_eq_add_neg, Real.rpow_add hR]
  rw [Real.div_rpow ha (by positivity), he]
  rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one] at h
  have hp := Real.rpow_pos_of_pos hR (-s)
  field_simp at h ⊢
  linarith only [h]

private theorem iterate (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (sub : Subsolution s Ω E) (x : Space n) (hx : Boundary x E)
    (inc : E ∩ ball x R ⊆ Ω) (hR : 0 < R) :
    let L := coefficient n s * 4 * (kernelMass n s).toReal
    let r := fun k : ℕ => R/2 + R/2^(k+1)
    let v := fun k => (vol).real (E ∩ ball x (r k)) / R^n
    (∃ m : ℝ, 0 < m ∧ ∀ k, m ≤ v k) ∧
    (∀ k, v (k+1) ^ exponent n s ≤ 2^(k+1) * (2*L+1) * v k) := by
  intro L r v
  constructor
  · have hpos : 0 < (vol).real (E ∩ ball x (R/2)) :=
      ENNReal.toReal_pos (hx _ (half_pos hR)).1.ne'
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))
    refine ⟨(vol).real (E ∩ ball x (R/2)) / R^n, by positivity, fun k => ?_⟩
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact measureReal_mono (inter_subset_inter_right _ (ball_subset_ball
      (show R/2 ≤ r k from le_add_of_nonneg_right (by positivity))))
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))
  intro k
  have hd : 0 < (2:ℝ)^(k+1) := by positivity
  have hdiff : r k - r (k+1) = R / (2 * 2^(k+1)) := by
    unfold r
    rw [pow_succ _ (k+1)]
    field_simp
    ring
  have hl : 0 ≤ r (k+1) := by unfold r; positivity
  have hlt : r (k+1) ≤ r k := sub_nonneg.mp (hdiff.trans_ge (by positivity))
  have ht : r k ≤ R := by
    have ht' : (2:ℝ) ≤ 2^(k+1) := by
      rw [pow_succ]
      linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
    unfold r
    linarith only [div_le_div_of_nonneg_left hR.le (by norm_num : (0:ℝ)<2) ht']
  have h := iteration hs hs' he sub x inc hR hl hlt ht
  rw [hdiff] at h
  have h' : v (k+1) ^ exponent n s ≤ 2^(k+1) * (2*L) * v k := by
    refine rescale s hR ENNReal.toReal_nonneg hd ?_
    unfold L
    exact h.trans_eq (by ring)
  have hv : 0 ≤ v k := div_nonneg ENNReal.toReal_nonneg (by positivity)
  exact h'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le) hv)

-- claim: F5-t4-1@2
/-- Theorem 4.1, pp. 6–7. At a boundary point of the normalized
representative every subsolution has uniform positive phase density.
For a finite-energy minimizer the same constant works for both phases,
with containment imposed separately for the phase under consideration. -/
theorem density (n : ℕ) [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ Ω E : Set (Space n), MeasurableSet E →
      ∀ x : Space n, Boundary x E → ∀ R : ℝ, 0 < R →
        (Subsolution s Ω E → E ∩ ball x R ⊆ Ω →
          c*R^n ≤ volume.real (E ∩ ball x R)) ∧
        (MeasurableSet Ω → Minimal s Ω E →
          (E ∩ ball x R ⊆ Ω → c*R^n ≤ volume.real (E ∩ ball x R)) ∧
          (Eᶜ ∩ ball x R ⊆ Ω → c*R^n ≤ volume.real (Eᶜ ∩ ball x R))) := by
  let L := coefficient n s * 4 * (kernelMass n s).toReal
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have ha : 0 < exponent n s := div_pos (by linarith) (by linarith)
  have ha' : exponent n s < 1 :=
    (div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith)
  have hv : 0 < volume.real (ball (0 : Space n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hL : 0 ≤ L := by unfold L coefficient constant; positivity
  obtain ⟨c, hc, lower⟩ := dyadicDensity ha ha' (show 0 < 2*L+1 by positivity)
  refine ⟨c, hc, fun Ω E he x hx R hR => ?_⟩
  have h (G : Set (Space n)) (hg : MeasurableSet G) (hG : Boundary x G)
      (sub : Subsolution s Ω G) (inc : G ∩ ball x R ⊆ Ω) :
      c*R^n ≤ volume.real (G ∩ ball x R) := by
    obtain ⟨a,b⟩ := iterate hs hs' hg sub x hG inc hR
    have h := lower _ a b
    rw [le_div_iff₀ (by positivity)] at h
    simpa only [Nat.zero_add, pow_one, add_halves] using h
  refine ⟨h E he hx, fun ho hm =>
    ⟨h E he hx (minimal_subsolution ho he hm), ?_⟩⟩
  have hxc : Boundary x Eᶜ := by
    intro r hr
    rw [compl_compl]
    exact (hx r hr).symm
  exact h Eᶜ he.compl hxc (minimal_subsolution ho he.compl (minimal_compl hm))

#print axioms density

end NonLocalLib.Application.F5Density
