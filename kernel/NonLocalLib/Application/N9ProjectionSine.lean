module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# N9 · A fixed-horizon pressure-symbol bound in dimension three

Du and Tian, arXiv:1805.08261v2 (2019), pp. 5–11, (3.9), Assumption 5
and (3.13). https://arxiv.org/pdf/1805.08261v2

Use the actual sine transform of the supplied radial kernel. Shifting
the negative part by half a period handles all oscillatory tails,
including a singular core for which the unweighted radial mass diverges.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.FixedHorizon
open MeasureTheory Set Real Filter Topology

variable {δ β ε c A : ℝ}

/-- At a fixed horizon, g(r) is the zero extension of r² times the
radial gradient kernel. The power law on (0, ε) includes the rescaling
of the positive prefactor and the core radius. -/
structure Gradient (g : ℝ → ℝ) (β : ℝ) : Prop where
  exponent : -1 < β
  nonnegative : ∀ r, 0 ≤ g r
  zero : ∀ r ≤ 0, g r = 0
  decreasing : AntitoneOn g (Ioi 0)
  moment : Integrable (fun r => r * g r)
  power : ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ r ∈ Ioo 0 ε, g r = c * r ^ (-1 - β)

variable {g : ℝ → ℝ} {s : ℝ}

def wave (g : ℝ → ℝ) (s r : ℝ) : ℝ := g r * sin (s * r)

def sineTransform (g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r, wave g s r

lemma Gradient.measurable (hg : Gradient g β) : Measurable g := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioi 0) measurableSet_Ioi
  · exact (antitoneOn_iff_antitone.mp hg.decreasing).measurable
  · have h : ((Ioi 0)ᶜ).domRestrict g = fun _ => 0 := by
      funext r
      exact hg.zero r.val (le_of_not_gt r.property)
    rw [h]
    exact measurable_const

lemma wave_bound (hg : Gradient g β) (s r : ℝ) : |wave g s r| ≤ |s| * (r * g r) := by
  by_cases hr : r ≤ 0
  · simp [wave, hg.zero r hr]
  rw [wave, abs_mul, abs_of_nonneg (hg.nonnegative r)]
  refine (mul_le_mul_of_nonneg_left abs_sin_le_abs (hg.nonnegative r)).trans_eq ?_
  rw [abs_mul, abs_of_pos (lt_of_not_ge hr)]
  ring

lemma wave_integrable (hg : Gradient g β) (s : ℝ) : Integrable (wave g s) := by
  have hm : Measurable (wave g s) := hg.measurable.mul
    ((measurable_const.mul measurable_id).sin)
  exact (hg.moment.const_mul |s|).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact wave_bound hg s r)

/-- Move the entire negative part back by one half period. The cancellation
is global and does not require the kernel itself to be integrable. -/
def pairedWave (g : ℝ → ℝ) (s r : ℝ) : ℝ :=
  max (wave g s r) 0 - max (-wave g s (r + π/s)) 0

lemma paired_integrable (hg : Gradient g β) (s : ℝ) :
    Integrable (pairedWave g s) :=
  (wave_integrable hg s).pos_part.sub'
    ((wave_integrable hg s).neg.pos_part.comp_add_right (π/s))

lemma paired_integral (hg : Gradient g β) (s : ℝ) :
    (∫ r, pairedWave g s r) = sineTransform g s := by
  have hi : Integrable (fun r => max (-wave g s r) 0) := (wave_integrable hg s).neg.pos_part
  unfold pairedWave
  rw [integral_sub (wave_integrable hg s).pos_part (hi.comp_add_right (π/s)),
    integral_add_right_eq_self (fun r => max (-wave g s r) 0) (π/s),
    ← integral_sub (wave_integrable hg s).pos_part hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  dsimp
  rcases le_total 0 (wave g s r) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

lemma wave_shift (g : ℝ → ℝ) (hs : 0 < s) (r : ℝ) :
    -wave g s (r + π/s) = g (r + π/s) * sin (s * r) := by
  rw [wave, mul_add, mul_div_cancel₀ _ hs.ne', sin_add_pi, mul_neg, neg_neg]

lemma paired_pos (hg : Gradient g β) (hs : 0 < s) {r : ℝ}
    (hp : 0 ≤ sin (s*r)) :
    pairedWave g s r = (g r - g (r + π/s)) * sin (s*r) := by
  rw [pairedWave, wave_shift g hs, wave,
    max_eq_left (mul_nonneg (hg.nonnegative _) hp),
    max_eq_left (mul_nonneg (hg.nonnegative _) hp), sub_mul]

lemma paired_nonneg (hg : Gradient g β) (hs : 0 < s) (r : ℝ) :
    0 ≤ pairedWave g s r := by
  have ht := div_pos pi_pos hs
  by_cases hp : sin (s*r) ≤ 0
  · rw [pairedWave, wave_shift g hs,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hg.nonnegative _) hp), sub_zero]
    exact le_max_right _ _
  by_cases hr : 0 < r
  · rw [paired_pos hg hs (le_of_not_ge hp)]
    exact mul_nonneg (sub_nonneg.mpr (hg.decreasing hr (show 0 < r + π/s by linarith)
      (by linarith))) (le_of_not_ge hp)
  have hz : r + π/s ≤ 0 := by
    by_contra! h
    have he : 0 < s*r + π := by
      simpa only [mul_add, mul_div_cancel₀ _ hs.ne'] using mul_pos hs h
    exact hp (sin_nonpos_of_nonpos_of_neg_pi_le
      (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hr)) (by linarith))
  rw [pairedWave, wave_shift g hs, hg.zero _ hz, zero_mul, max_self, sub_zero]
  exact le_max_right _ _

lemma sine_nonneg (hg : Gradient g β) (hs : 0 ≤ s) : 0 ≤ sineTransform g s := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simp [sineTransform, wave]
  · rw [← paired_integral hg]
    exact integral_nonneg (paired_nonneg hg h)

lemma core_gap (hg : Gradient g β)
    (hpow : ∀ r ∈ Ioo 0 ε, g r = c * r ^ (-1 - β))
    (hs : 0 < s) {r : ℝ} (hr : 0 < r) (he : 2*r < ε) (ht : r ≤ π/s) :
    (1 - (2 : ℝ) ^ (-1 - β)) * g r ≤ g r - g (r + π/s) := by
  have h₂ : g (2*r) = (2 : ℝ) ^ (-1 - β) * g r := by
    rw [hpow _ ⟨by positivity,he⟩, hpow _ ⟨hr,by linarith⟩, Real.mul_rpow (by norm_num) hr.le]
    ring
  have h : g (r + π/s) ≤ g (2*r) := hg.decreasing
    (show 0 < 2*r by positivity) (show 0 < r + π/s by positivity) (by linarith)
  linarith

lemma core_scale (hA : 1 ≤ A) {a : ℝ} (ha : 0 < a) (he : 4*a < ε)
    (hpow : ∀ r ∈ Ioo 0 ε, g r = c * r ^ (-1 - β)) :
    g (2*a / A) = c * (2*a) ^ (-1 - β) * (A ^ β * A) := by
  have hpos := zero_lt_one.trans_le hA
  have hsmall : 2*a / A < ε := (div_le_self (by positivity) hA).trans_lt (by linarith)
  rw [hpow _ ⟨by positivity,hsmall⟩, div_rpow (by positivity) hpos.le,
    show -1 - β = -(β + 1) by ring, rpow_neg hpos.le, rpow_add_one hpos.ne', div_inv_eq_mul]
  ring

/-- A single frequency-independent subinterval after scaling supplies
the full power lower bound, including the transition frequencies. -/
theorem sine_lower (hg : Gradient g β) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 1 ≤ A → ∀ s : ℝ, A / 2 ≤ s → s ≤ A →
      K * A ^ β ≤ sineTransform g s := by
  obtain ⟨ε,c,hε,hc,hpow⟩ := hg.power
  let a := min (ε/8) (π/8)
  have ha : 0 < a := by unfold a; positivity
  have he : 4*a < ε := by unfold a; linarith [min_le_left (ε/8) (π/8)]
  have hp : 2*a < π/2 := by unfold a; linarith [min_le_right (ε/8) (π/8), pi_pos]
  have hsine : 0 < sin (a/2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hgap : 0 < 1 - (2 : ℝ) ^ (-1 - β) := sub_pos.mpr <|
    rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hg.exponent])
  let D := (1 - (2 : ℝ) ^ (-1 - β)) * (c * (2*a) ^ (-1 - β)) * sin (a/2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨a * D, mul_pos ha hD, ?_⟩
  intro A hA s hl hu
  have hpos := zero_lt_one.trans_le hA
  have hs : 0 < s := by linarith
  have hbound (r : ℝ) (hr : r ∈ Icc (a/A) (2*a/A)) :
      D * (A ^ β * A) ≤ pairedWave g s r := by
    have hrp := (div_pos ha hpos).trans_le hr.1
    have hrA := (div_le_iff₀ hpos).mp hr.1
    have hAr := (le_div_iff₀ hpos).mp hr.2
    have hlo : a / 2 ≤ s*r := by nlinarith
    have hhi : s*r ≤ 2*a := by nlinarith
    have ht := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ a/2)
      (hhi.trans hp.le) hlo
    have hsin := hsine.le.trans ht
    have h₁ : 2*r < ε := by nlinarith
    have h₂ : r ≤ π/s := (le_div_iff₀ hs).mpr (by linarith [pi_pos])
    have h₃ := core_gap hg hpow hs hrp h₁ h₂
    have h₄ : g (2*a/A) ≤ g r :=
      hg.decreasing hrp (show 0 < 2*a/A by positivity) hr.2
    rw [paired_pos hg hs hsin]
    calc
      _ = (1 - (2 : ℝ) ^ (-1 - β)) * g (2*a/A) * sin (a/2) := by
        rw [core_scale hA ha he hpow]
        unfold D
        ring
      _ ≤ (1 - (2 : ℝ) ^ (-1 - β)) * g r * sin (s*r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₄ hgap.le) ht hsine.le
          (mul_nonneg hgap.le (hg.nonnegative _))
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ hsin
  rw [← paired_integral hg]
  calc
    _ = ∫ _r in Icc (a/A) (2*a/A), D * (A ^ β * A) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left
        (sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) hpos.le))]
      field_simp
      ring
    _ ≤ ∫ r in Icc (a/A) (2*a/A), pairedWave g s r :=
      setIntegral_mono_on (integrableOn_const) (paired_integrable hg s).integrableOn
        measurableSet_Icc hbound
    _ ≤ _ := setIntegral_le_integral (paired_integrable hg s)
      (Filter.Eventually.of_forall (paired_nonneg hg hs))

def angles := Icc (0 : ℝ) (π/2)

def sector := Icc (π/6) (π/3)

lemma sector_subset : sector ⊆ angles := by
  intro φ hφ
  exact ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2, pi_pos]⟩

lemma sector_lower {φ : ℝ} (hφ : φ ∈ sector) :
    1/2 ≤ cos φ ∧ 1/2 ≤ sin φ := by
  constructor
  · rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (sector_subset hφ).1 (by linarith [pi_pos]) hφ.2
  · rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (sector_subset hφ).2 hφ.1

lemma angle_nonneg {φ : ℝ} (hφ : φ ∈ angles) : 0 ≤ cos φ ∧ 0 ≤ sin φ :=
  ⟨cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, pi_pos],hφ.2⟩,
   sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, pi_pos])⟩

lemma sector_integral {f : ℝ → ℝ} {B : ℝ} (hf : IntegrableOn f angles)
    (hn : ∀ φ ∈ angles, 0 ≤ f φ) (hb : ∀ φ ∈ sector, B ≤ f φ) :
    (π / 6) * B ≤ ∫ φ in angles, f φ := by
  calc
    _ = ∫ _φ in sector, B := by
      rw [setIntegral_const, smul_eq_mul, sector, volume_real_Icc, max_eq_left (by linarith [pi_pos])]
      ring
    _ ≤ ∫ φ in sector, f φ := setIntegral_mono_on
      (integrableOn_const (show volume sector ≠ ⊤ by unfold sector; finiteness))
      (hf.mono_set sector_subset) measurableSet_Icc hb
    _ ≤ _ := setIntegral_mono_set hf (ae_restrict_of_forall_mem measurableSet_Icc hn)
      (Filter.Eventually.of_forall fun _ h => sector_subset h)

/-- Formula (3.9) in dimension three. The radial area factor r²
is already in the zero-extended profile g. -/
def gradientIntegrand (g : ℝ → ℝ) (A φ : ℝ) :=
  cos φ * sin φ * sineTransform g (A * cos φ)

def gradientSymbol (g : ℝ → ℝ) (A : ℝ) :=
  4 * π * ∫ φ in angles, gradientIntegrand g A φ

lemma gradientIntegrand_continuous (hg : Gradient g β) (A : ℝ) :
    Continuous (gradientIntegrand g A) := by
  have hs : Continuous (fun φ => sineTransform g (A * cos φ)) := by
    apply continuous_of_dominated (F := fun φ => wave g (A * cos φ))
      (fun φ => (wave_integrable hg _).aestronglyMeasurable) _ (hg.moment.const_mul |A|)
    · exact Filter.Eventually.of_forall fun r => by unfold wave; fun_prop
    · intro φ
      refine Filter.Eventually.of_forall fun r => ?_
      rw [Real.norm_eq_abs]
      have hnr : 0 ≤ r * g r := by
        by_cases hr : r ≤ 0
        · rw [hg.zero _ hr, mul_zero]
        exact mul_nonneg (le_of_not_ge hr) (hg.nonnegative r)
      exact (wave_bound hg _ _).trans <| mul_le_mul_of_nonneg_right
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) hnr
  exact (continuous_cos.mul continuous_sin).mul hs

theorem gradient_lower (hg : Gradient g β) :
    ∃ B : ℝ, 0 < B ∧ ∀ A : ℝ, 1 ≤ A → B * A ^ β ≤ gradientSymbol g A := by
  obtain ⟨K,hK,hs⟩ := sine_lower hg
  refine ⟨4 * π * (π/6) * (K/4), by positivity, ?_⟩
  intro A hA
  have h₀ := zero_lt_one.trans_le hA
  have hi : IntegrableOn (gradientIntegrand g A) angles volume :=
    (gradientIntegrand_continuous hg A).continuousOn.integrableOn_compact
      (show IsCompact angles from isCompact_Icc)
  have hn (φ : ℝ) (hφ : φ ∈ angles) : 0 ≤ gradientIntegrand g A φ := by
    obtain ⟨hc,ht⟩ := angle_nonneg hφ
    exact mul_nonneg (mul_nonneg hc ht) (sine_nonneg hg (mul_nonneg h₀.le hc))
  have hb (φ : ℝ) (hφ : φ ∈ sector) : K/4 * A ^ β ≤ gradientIntegrand g A φ := by
    obtain ⟨hc,ht⟩ := sector_lower hφ
    have h := hs A hA (A * cos φ) (by nlinarith)
      (mul_le_of_le_one_right h₀.le (cos_le_one _))
    have hp : 1/4 ≤ cos φ * sin φ := by nlinarith
    refine le_trans (le_of_eq (by ring)) (mul_le_mul hp h (by positivity)
      (by linarith : 0 ≤ cos φ * sin φ))
  unfold gradientSymbol
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (sector_integral hi hn hb) (by positivity : 0 ≤ 4 * π))

#print axioms sine_lower
#print axioms gradient_lower

end NonLocalLib.Application.N9.FixedHorizon
