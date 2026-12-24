module

public import NonLocalLib.Application.P6
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# P6 · Vanishing of complete resonant Fourier modes

Du and Tian, arXiv:1710.05119v1 (2017), §5, PDF pp. 8–10,
the example following Lemma 2.
https://arxiv.org/pdf/1710.05119v1

We use the full horizon integral with the even rescaled kernel.
The constant-ratio hypothesis is on the open interval, so the endpoint
values of the density do not matter.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Resonance
open MeasureTheory Set NonLocalLib.Kernel.Periodic

local instance period_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {δ c : ℝ} {ρ : ℝ → ℝ}

def increment (ρ : ℝ → ℝ) (u : Torus → ℂ) (x : Torus) (z : ℝ) :=
  ((ρ z / z : ℝ) : ℂ) * (u (x + (z : Torus)) - u x)

def fullGradient (δ : ℝ) (ρ : ℝ → ℝ) (u : Torus → ℂ) (x : Torus) :=
  ∫ z in (-δ)..δ, increment ρ u x z

lemma ratio_ae {a b : ℝ} (hr : ∀ z ∈ Ioo a b, ρ z / z = c) :
    (fun z => ρ z / z) =ᵐ[volume.restrict (Ioc a b)] fun _ => c := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact hr z hz

lemma increment_integrable {a b : ℝ} (hab : a ≤ b)
    (hr : ∀ z ∈ Ioo a b, ρ z / z = c) {u : Torus → ℂ} (hu : Continuous u) (x : Torus) :
    IntervalIntegrable (increment ρ u x) volume a b := by
  have hc : Continuous (fun z : ℝ => (c : ℂ) * (u (x + (z : Torus)) - u x)) := by
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (hc.intervalIntegrable _ _)).congr_fun_ae
  filter_upwards [ratio_ae hr] with z hz
  simp only [increment,show ρ z / z = c from hz]

lemma reflected_ratio (he : Function.Even ρ) (hr : ∀ z ∈ Ioo 0 δ, ρ z / z = c) :
    ∀ z ∈ Ioo (-δ) 0, ρ z / z = -c := by
  intro z hz
  have h := hr (-z) ⟨neg_pos.mpr hz.2,neg_lt.mp hz.1⟩
  rw [he z,div_neg] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Reflect the negative half and combine the two ordinary integrals.
The interval is absolutely integrable before this pairing. -/
theorem pair_halves (hd : 0 < δ) (he : Function.Even ρ)
    (hr : ∀ z ∈ Ioo 0 δ, ρ z / z = c) {u : Torus → ℂ} (hu : Continuous u) (x : Torus) :
    IntervalIntegrable (increment ρ u x) volume (-δ) δ ∧
    fullGradient δ ρ u x = gradient δ ρ u x := by
  have hpos := increment_integrable hd.le hr hu x
  have hneg := increment_integrable (neg_nonpos.mpr hd.le) (reflected_ratio he hr) hu x
  let r := fun z : ℝ => increment ρ u x (-z)
  have hi : IntervalIntegrable r volume 0 δ := by
    have hc : Continuous (fun z : ℝ => (-c:ℂ) * (u (x - (z : Torus)) - u x)) := by
      fun_prop
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le]
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mp
      (hc.intervalIntegrable _ _)).congr_fun_ae
    filter_upwards [ratio_ae hr] with z hz
    simp only [r,increment,he z,div_neg,show ρ z / z = c from hz,
      AddCircle.coe_neg,sub_eq_add_neg,Complex.ofReal_neg]
  have hi' : (∫ z in (0:ℝ)..δ, r z) = ∫ z in (-δ)..0, increment ρ u x z := by
    rw [show r = fun z => increment ρ u x (-z) from rfl, intervalIntegral.integral_comp_neg,
      neg_zero]
  refine ⟨hneg.trans hpos,?_⟩
  rw [fullGradient, ← intervalIntegral.integral_add_adjacent_intervals hneg hpos, ← hi',
    ← intervalIntegral.integral_add hi hpos, intervalIntegral.integral_of_le hd.le,
    gradient, Stencil.action]
  apply integral_congr_ae
  filter_upwards with z
  simp only [r,increment,he z,div_neg,AddCircle.coe_neg,Complex.ofReal_neg,
    id,odd_sample,sub_eq_add_neg]
  ring

lemma integrable_factor (hd : 0 < δ) (hr : ∀ z ∈ Ioo 0 δ, ρ z / z = c) (n : ℤ) :
    IntegrableOn (fun z => ((ρ z / z : ℝ):ℂ) * odd.factor 1 n z) (Ioc (0:ℝ) δ) := by
  have hc : Continuous (fun z : ℝ => (c:ℂ) * odd.factor 1 n z) := by
    simp_rw [odd_factor]
    fun_prop
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mp
    (hc.intervalIntegrable _ _)).congr_fun_ae
  filter_upwards [ratio_ae hr] with z hz
  simp only [show ρ z / z = c from hz]

lemma symbol_zero (hd : 0 < δ) (hr : ∀ z ∈ Ioo 0 δ, ρ z / z = c)
    {n : ℤ} (hn : n ≠ 0) (hm : ∃ k : ℤ, (n : ℝ) * δ = k) :
    odd.symbol 1 (volume.restrict (Ioc (0:ℝ) δ)) (fun z => ρ z / z) id n = 0 := by
  have h := (zeroMode hd hn (ratio_ae hr) hm).1
  rw [odd_symbol]
  simp only [frequency, div_one, id, factor, sineMoment] at h ⊢
  rw [h]
  simp

/-- Every nonzero resonant mode, with its arbitrary complex amplitude,
has zero gradient. This also holds for any finite sum of such modes. -/
theorem finiteModes (hd : 0 < δ) (he : Function.Even ρ)
    (hr : ∀ z ∈ Ioo 0 δ, ρ z / z = c)
    (s : Finset ℤ) (a : ℤ → ℂ)
    (h : ∀ n ∈ s, n ≠ 0 ∧ ∃ k : ℤ, (n:ℝ) * δ = k) (x : Torus) :
    let u := fun y : Torus => ∑ n ∈ s, a n * AddCircle.fourier n y
    IntervalIntegrable (increment ρ u x) volume (-δ) δ ∧
    fullGradient δ ρ u x = 0 := by
  let u := fun y : Torus => ∑ n ∈ s, a n * AddCircle.fourier n y
  have hu : Continuous u := by unfold u; fun_prop
  obtain ⟨hi,heq⟩ := pair_halves hd he hr hu x
  refine ⟨hi, heq.trans ?_⟩
  rw [gradient]
  unfold u
  rw [odd.action_sum _ _ id s a (fun n _ => integrable_factor hd hr n)]
  apply Finset.sum_eq_zero
  intro n hn
  rw [symbol_zero hd hr (h n hn).1 (h n hn).2, zero_mul,zero_mul]

-- claim: P6-result-3@1
/-- Apply the example to the scaled profile of (3.1), with no extra
endpoint assumption. The proof needs only evenness and the ratio on
the positive open half. -/
theorem resonantGradient (hd : 0 < δ) (he : Function.Even ρ)
    (hr : ∀ z ∈ Ioo 0 δ, (ρ (z/δ) / δ) / z = c)
    (n : ℤ) (hn : n ≠ 0) (hm : ∃ k : ℤ, (n:ℝ) * δ = k)
    (x : Torus) :
    let q := fun z => ρ (z/δ) / δ
    IntervalIntegrable (increment q (AddCircle.fourier n) x) volume (-δ) δ ∧
    fullGradient δ q (AddCircle.fourier n) x = 0 := by
  have hq : Function.Even (fun z => ρ (z/δ) / δ) := by
    intro z
    dsimp only
    rw [neg_div,he]
  simpa only [Finset.sum_singleton,one_mul] using
    finiteModes hd hq hr {n} (fun _ => 1) (by simpa using And.intro hn hm) x

#print axioms pair_halves
#print axioms finiteModes
#print axioms resonantGradient

end NonLocalLib.Application.P6.Resonance
