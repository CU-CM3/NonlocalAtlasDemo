module

public import NonLocalLib.Application.F7Critical
public import NonLocalLib.Kernel.Fractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F7 · Fractional energies of localized functions

For a cutoff supported in S up to null sets, the whole-space fractional
norm is controlled by the fractional norm on S. The mixed terms use
an integrable radial majorant at both zero and infinity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F7Cutoff
open MeasureTheory NonLocalLib.Application.F7Critical NonLocalLib.Application.F7 Filter Topology Set Metric
open scoped ENNReal NNReal

variable {p s : ℝ}

theorem plus (hp : 0 < p) (a b : ℝ) :
    |a+b| ^ p ≤ (2:ℝ)^p * (|a|^p + |b|^p) := by
  rcases le_total |a| |b| with h|h
  · have h' : |a+b| ≤ 2*|b| := by linarith only [abs_add_le a b, h]
    refine (Real.rpow_le_rpow (abs_nonneg _) h' hp.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have h' : |a+b| ≤ 2*|a| := by linarith only [abs_add_le a b, h]
  refine (Real.rpow_le_rpow (abs_nonneg _) h' hp.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g χ : E → ℝ} {K : ℝ≥0} {S : Set E}

def control (χ : E → ℝ) (K : ℝ≥0) :=
  LipschitzWith K χ ∧ ∀ x, χ x ∈ Icc (0:ℝ) 1

def weight (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s d : ℝ) :=
  min d 1 * d ^ (-dim E - s)

def factor (K : ℝ≥0) (p : ℝ) := ((K:ℝ) + 1)^p

theorem factor_pos (K : ℝ≥0) (p : ℝ) : 0 < factor K p := by
  unfold factor
  positivity

private theorem cutoff_difference (hp : 1 ≤ p) (hs : 0 < s) (hs' : s < 1)
    (hc : control χ K) (x y : E) :
    |χ x - χ y|^p / dist x y^(dim E+s*p) ≤ factor K p * weight E s (dist x y) := by
  have hp' := zero_lt_one.trans_le hp
  have hk : 1 ≤ (K:ℝ)+1 := by simp
  have hk' := zero_lt_one.trans_le hk
  rcases eq_or_ne x y with he|he
  · rw [he, sub_self, abs_zero, Real.zero_rpow hp'.ne', zero_div]
    unfold factor weight
    simp
  have hd := dist_pos.mpr he
  unfold factor weight
  by_cases h : dist x y ≤ 1
  · have h₁ : |χ x - χ y| ≤ ((K:ℝ)+1)*dist x y := by
      rw [← Real.dist_eq]
      exact (hc.1.dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le)
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h₁ hp'.le)
      (by positivity)).trans ?_
    rw [Real.mul_rpow hk'.le hd.le, mul_div_assoc, min_eq_left h,
      ← Real.rpow_sub hd]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_comm (dist x y), ← Real.rpow_add_one hd.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hd h (by nlinarith)
  have hgt := lt_of_not_ge h
  have h₁ : |χ x - χ y| ≤ (K:ℝ)+1 := by
    rw [abs_le]
    constructor <;> linarith only [(hc.2 x).1, (hc.2 x).2, (hc.2 y).1, (hc.2 y).2, hk]
  refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h₁ hp'.le)
    (by positivity)).trans ?_
  rw [min_eq_right hgt.le, one_mul, div_eq_mul_inv, ← Real.rpow_neg hd.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hgt.le
    (by nlinarith)) (by positivity)

def mass (f : E → ℝ) (p : ℝ) (S : Set E) :=
  S.indicator (fun x => |f x|^p)

def internal (f : E → ℝ) (s p : ℝ) (S : Set E) (x y : E) :=
  S.indicator (fun a => S.indicator (fun b =>
    |f a - f b|^p / dist a b^(dim E+s*p)) y) x

private theorem pair_bound (hp : 1 ≤ p) (hs : 0 < s) (hs' : s < 1)
    (hc : control χ K) (f : E → ℝ) {x y : E}
    (hx : x ∉ S → χ x = 0) (hy : y ∉ S → χ y = 0) :
    |χ x * f x - χ y * f y|^p / dist x y^(dim E+s*p) ≤
      (2:ℝ)^p * (internal f s p S x y +
      factor K p * (mass f p S x * weight E s (dist x y) +
        mass f p S y * weight E s (dist x y))) := by
  classical
  have hp' := zero_lt_one.trans_le hp
  have ht : 1 ≤ (2:ℝ)^p := Real.one_le_rpow (by norm_num) hp'.le
  have hD := cutoff_difference hp hs hs' hc x y
  have h₀ : 0 ≤ weight E s (dist x y) := by unfold weight; positivity
  by_cases h : x ∈ S
  · by_cases h' : y ∈ S
    · simp only [internal, mass, indicator_of_mem h, indicator_of_mem h']
      rw [show χ x * f x - χ y * f y = χ y * (f x - f y) + (χ x - χ y)*f x by ring]
      refine (div_le_div_of_nonneg_right (plus hp' _ _) (by positivity)).trans ?_
      rw [mul_div_assoc, add_div, abs_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_div_assoc, mul_div_right_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hb := Real.rpow_le_rpow (abs_nonneg (χ y))
        (show |χ y| ≤ 1 by rw [abs_of_nonneg (hc.2 y).1]; exact (hc.2 y).2) hp'.le
      rw [Real.one_rpow] at hb
      refine add_le_add (mul_le_of_le_one_left (by positivity) hb) ?_
      refine (mul_le_mul_of_nonneg_right hD (by positivity)).trans ?_
      rw [mul_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (factor_pos K p).le
    rw [hy h', zero_mul, sub_zero, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      mul_div_right_comm]
    rw [hy h', sub_zero] at hD
    simp only [internal, mass, indicator_of_mem h, indicator_of_notMem h', zero_mul, add_zero,
      zero_add]
    refine (mul_le_mul_of_nonneg_right hD (by positivity)).trans ?_
    rw [mul_right_comm, mul_assoc]
    exact le_mul_of_one_le_left (by have hfac := factor_pos K p; positivity) ht
  rw [hx h, zero_mul, zero_sub, abs_neg]
  by_cases h' : y ∈ S
  · rw [hx h, zero_sub, abs_neg] at hD
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_div_right_comm]
    simp only [internal, mass, indicator_of_notMem h, indicator_of_mem h', zero_mul, zero_add]
    refine (mul_le_mul_of_nonneg_right hD (by positivity)).trans ?_
    rw [mul_right_comm, mul_assoc]
    exact le_mul_of_one_le_left (by have hfac := factor_pos K p; positivity) ht
  simp [internal, mass, h, h', hy h', Real.zero_rpow hp'.ne']


variable [MeasurableSpace E] {μ : Measure E}

def total (μ : Measure E) (f : E → ℝ) (s p : ℝ) :=
  lpMoment μ f p + energy μ f s p

def radial (μ : Measure E) (s : ℝ) :=
  ∫⁻ z : E, ENNReal.ofReal (weight E s ‖z‖) ∂μ

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure]

theorem radial_finite (hs : 0 < s) (hs' : s < 1) : radial μ s ≠ ∞ := by
  have h := NonLocalLib.Kernel.Fractional.majorant_integrable (μ := μ) hs hs' 1 1 (1/2)
  have hw : Integrable (fun z : E => weight E s ‖z‖) μ := by
    refine h.congr (Eventually.of_forall ?_)
    intro z
    unfold NonLocalLib.Kernel.Fractional.majorant weight dim
    simp only [min_def]
    split <;> norm_num
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono ?_) hw.hasFiniteIntegral)
  intro z
  simp only [Real.eNorm_eq_ofReal (show 0 ≤ weight E s ‖z‖ by unfold weight; positivity)]
  exact le_rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem radial_translate (μ : Measure E) [μ.IsAddHaarMeasure] (s : ℝ) (x : E) :
    (∫⁻ y : E, ENNReal.ofReal (weight E s (dist x y)) ∂μ) = radial μ s := by
  rw [← lintegral_add_left_eq_self (fun y : E => ENNReal.ofReal (weight E s (dist x y))) x]
  simp [radial]

def price (μ : Measure E) (s p : ℝ) (K : ℝ≥0) :=
  1 + ENNReal.ofReal ((2:ℝ)^p) *
    (1 + ENNReal.ofReal (factor K p) * (radial μ s + radial μ s))

theorem price_finite (hs : 0 < s) (hs' : s < 1) : price μ s p K ≠ ∞ := by
  have := radial_finite (μ := μ) hs hs'
  unfold price
  finiteness

omit [Nontrivial E] in
theorem localized (hp : 1 ≤ p) (hs : 0 < s) (hs' : s < 1)
    (hc : control χ K) (hf : Measurable f) (hS : MeasurableSet S)
    (hsup : ∀ᵐ x ∂μ, x ∉ S → χ x = 0) :
    total μ (fun x => χ x * f x) s p ≤ price μ s p K * total (μ.restrict S) f s p := by
  classical
  have hp' := zero_lt_one.trans_le hp
  let M (x : E) := ENNReal.ofReal (mass f p S x)
  have cM : M = S.indicator (fun x => ENNReal.ofReal |f x| ^ p) := by
    funext x
    by_cases h : x ∈ S <;> simp [M, mass, h, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'.le]
  have mM : Measurable M := cM.symm ▸ (Measurable.indicator (by fun_prop) hS)
  have hM : (∫⁻ x, M x ∂μ) = lpMoment (μ.restrict S) f p := by
    rw [cM, lintegral_indicator hS]
    rfl
  have hl : lpMoment μ (fun x => χ x * f x) p ≤ lpMoment (μ.restrict S) f p := by
    rw [← hM, cM]
    apply lintegral_mono_ae
    filter_upwards [hsup] with x hx
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      apply ENNReal.rpow_le_rpow _ hp'.le
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, abs_of_nonneg (hc.2 x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hc.2 x).2
    simp [h, hx h, ENNReal.zero_rpow_of_pos hp']
  let G (z : E × E) := M z.1 * ENNReal.ofReal (weight E s (dist z.1 z.2))
  have mG : Measurable G := by unfold G weight; fun_prop
  have hG : (∫⁻ z, G z ∂μ.prod μ) = lpMoment (μ.restrict S) f p * radial μ s := by
    rw [lintegral_prod _ mG.aemeasurable, ← hM,
      ← lintegral_mul_const _ mM]
    refine lintegral_congr (fun x => ?_)
    change (∫⁻ y, M x * ENNReal.ofReal (weight E s (dist x y)) ∂μ) = _
    rw [lintegral_const_mul' _ _ (show M x ≠ ∞ from ENNReal.ofReal_ne_top), radial_translate]
  let I := (S ×ˢ S).indicator (fun z : E × E => row f s p z.1 z.2)
  have mI : Measurable I := by
    refine Measurable.indicator ?_ (hS.prod hS)
    unfold row
    fun_prop
  have hI : (∫⁻ z, I z ∂μ.prod μ) = energy (μ.restrict S) f s p := by
    unfold I
    rw [lintegral_indicator (hS.prod hS), ← Measure.prod_restrict, lintegral_prod _ (by
      unfold row
      fun_prop)]
    rfl
  let A := ENNReal.ofReal ((2:ℝ)^p)
  let B := ENNReal.ofReal (factor K p)
  have hE : energy μ (fun x => χ x * f x) s p ≤
      ∫⁻ z, A * (I z + B * (G z + G z.swap)) ∂μ.prod μ := by
    have hχ := hc.1.continuous.measurable
    have hr : Measurable (fun z : E × E => row (fun x => χ x*f x) s p z.1 z.2) := by
      unfold row
      fun_prop
    unfold energy
    rw [← lintegral_prod _ hr.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsup,
      Measure.quasiMeasurePreserving_snd.ae hsup] with z hx hy
    rcases z with ⟨x,y⟩
    have hMx : 0 ≤ mass f p S x := indicator_nonneg (by intros; positivity) _
    have hMy : 0 ≤ mass f p S y := indicator_nonneg (by intros; positivity) _
    have hw : 0 ≤ weight E s (dist x y) := by unfold weight; positivity
    have hB := factor_pos K p
    have hi : 0 ≤ internal f s p S x y := indicator_nonneg
      (fun a _ => indicator_nonneg (by intros; positivity) _) _
    refine (ENNReal.ofReal_le_ofReal (pair_bound hp hs hs' hc f (x := x) (y := y) hx hy)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hi (by positivity),
      ENNReal.ofReal_mul hB.le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hMx, ENNReal.ofReal_mul hMy]
    by_cases h : x ∈ S <;> by_cases h' : y ∈ S <;>
      simp [I, G, M, A, B, row, internal, h, h', dist_comm y x]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left mI,
    lintegral_const_mul _ (by fun_prop), lintegral_add_left mG, lintegral_prod_swap, hG, hI] at hE
  have hm : lpMoment (μ.restrict S) f p ≤ total (μ.restrict S) f s p := le_self_add
  have he : energy (μ.restrict S) f s p ≤ total (μ.restrict S) f s p := le_add_self
  unfold price
  rw [add_mul, one_mul, mul_assoc, add_mul, one_mul, mul_assoc, add_mul]
  exact add_le_add (hl.trans hm) (hE.trans (mul_le_mul_right
    (add_le_add he (mul_le_mul_right
      (add_le_add (by rw [mul_comm]; exact mul_le_mul_right hm _)
        (by rw [mul_comm]; exact mul_le_mul_right hm _)) _)) _))

end NonLocalLib.Application.F7Cutoff
