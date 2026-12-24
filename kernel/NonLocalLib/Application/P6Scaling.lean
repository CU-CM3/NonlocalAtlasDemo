module

public import NonLocalLib.Application.P6
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-!
# P6 · Scaling the unit profile and evaluating each Fourier mode

Du and Tian, arXiv:1710.05119v1 (2017), equations (3.1), (5.2)–(5.3),
Lemma 1 and the fixed-frequency limit, PDF pp. 8–10.
https://arxiv.org/pdf/1710.05119v1
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set Filter Topology NonLocalLib.Kernel.Periodic
open AddCircle (haarAddCircle)
open Complex (I)
open scoped Real

local instance period_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {δ : ℝ} {ρ : ℝ → ℝ}

/-- Only the values in the integration interval affect the discretely
indexed Fourier multipliers. The profile need not be regular at zero. -/
structure Profile (ρ : ℝ → ℝ) : Prop where
  even : Function.Even ρ
  nonnegative : ∀ z ∈ Icc (-1:ℝ) 1, 0 ≤ ρ z
  unit : (∫ z in (-1:ℝ)..1, ρ z) = 1

def scaled (ρ : ℝ → ℝ) (δ z : ℝ) := ρ (z / δ) / δ

lemma Profile.scaled_even (H : Profile ρ) (δ : ℝ) : Function.Even (scaled ρ δ) := by
  intro z
  rw [scaled,scaled,neg_div,H.even]

lemma Profile.half (H : Profile ρ) : 2 * (∫ z in (0:ℝ)..1, ρ z) = 1 := by
  have hi : IntervalIntegrable ρ volume (-1) 1 := by
    by_contra hn
    exact one_ne_zero (H.unit.symm.trans (intervalIntegral.integral_undef hn))
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp hi
  have h₁ : IntervalIntegrable ρ volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 0)).mpr
      (hi'.mono_set (Ioc_subset_Ioc le_rfl zero_le_one))
  have h₂ : IntervalIntegrable ρ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hi'.mono_set (Ioc_subset_Ioc (by norm_num) le_rfl))
  have hr := intervalIntegral.integral_comp_neg (a := 0) (b := 1) ρ
  have hf : (fun z => ρ (-z)) = ρ := funext H.even
  rw [hf,neg_zero] at hr
  have hm := H.unit
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, ← hr, ← two_mul] at hm
  exact hm

theorem Profile.halfMass (H : Profile ρ) (hd : 0 < δ) :
    HalfMass δ (scaled ρ δ) := by
  have hm : 2 * (∫ z in (0:ℝ)..δ, scaled ρ δ z) = 1 := by
    simp only [scaled]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_div ρ hd.ne',
      zero_div, div_self hd.ne', smul_eq_mul, mul_div_cancel_left₀ _ hd.ne',H.half]
  refine ⟨?_,?_,by rwa [intervalIntegral.integral_of_le hd.le] at hm⟩
  · intro z hz
    exact div_nonneg (H.nonnegative _ ⟨(by norm_num : (-1:ℝ) ≤ 0).trans
      (div_nonneg hz.1.le hd.le), (div_le_one hd).mpr hz.2⟩) hd.le
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le]
    by_contra hn
    rw [intervalIntegral.integral_undef hn,mul_zero] at hm
    exact zero_ne_one hm

lemma Profile.mode_integrable (H : Profile ρ) (hd : 0 < δ) (n : ℤ) :
    IntegrableOn (fun z => ((scaled ρ δ z / z : ℝ):ℂ) * odd.factor 1 n z)
      (Ioc (0:ℝ) δ) := by
  have h := ((H.halfMass hd).integrable_ratio (2 * π * n)).ofReal (𝕜 := ℂ)
  apply (h.const_mul (I*2)).congr
  filter_upwards with z
  change I * 2 * ((scaled ρ δ z / z * Real.sin (2 * π * n * z):ℝ):ℂ) = _
  rw [odd_factor, frequency, div_one, Complex.ofReal_mul]
  ring

/-- The original multiplier on every individual mode, with integrability.
The limit is for each fixed integer, with no uniformity over modes. -/
theorem modeAndLimit (H : Profile ρ) (n : ℤ) :
    (∀ δ > 0, ∀ x : Torus,
      IntegrableOn (fun z : ℝ => ((scaled ρ δ z / z:ℝ):ℂ) *
        (AddCircle.fourier n (x + (z:Torus)) - AddCircle.fourier n (x - (z:Torus))))
        (Ioc (0:ℝ) δ) ∧
      gradient δ (scaled ρ δ) (AddCircle.fourier n) x =
        I * factor δ (scaled ρ δ) n * AddCircle.fourier n x) ∧
    Tendsto (fun δ => factor δ (scaled ρ δ) n) (𝓝[>] 0) (𝓝 (2 * π * n)) := by
  refine ⟨fun δ hd x => ⟨?_,?_⟩,sine_limit (fun _ h => H.halfMass h) _⟩
  · apply ((H.mode_integrable hd n).mul_const (AddCircle.fourier n x)).congr
    filter_upwards with z
    rw [← odd_sample,odd.sample_wave,mul_assoc]
  · rw [gradient,odd.action_wave,odd_symbol]
    simp only [factor,sineMoment,frequency,div_one,id]

#print axioms Profile.halfMass
#print axioms modeAndLimit

end NonLocalLib.Application.P6.Scaling
