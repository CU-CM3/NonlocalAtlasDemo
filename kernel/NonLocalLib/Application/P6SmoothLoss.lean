module

public import NonLocalLib.Application.P6CompletedGradient
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P6 · High-frequency loss of the energy estimate

Du and Tian, arXiv:1710.05119v1 (2017), equations (3.1)–(3.5), (5.1),
and §5, PDF p. 10, the discussion before Assumption 1.
https://arxiv.org/pdf/1710.05119v1

An integrable ratio gives decay of the multipliers. The test functions
are smooth real cosines with mean zero. Their gradients are evaluated
by the full integral before pairing the two halves of the horizon.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set Filter Topology NonLocalLib.Kernel.Periodic
open AddCircle (haarAddCircle)
open scoped Real

local instance period_loss_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {δ : ℝ} {ρ q : ℝ → ℝ} {u : Torus → ℝ}

/-- The two-sided increment from (3.2). -/
def increment (q : ℝ → ℝ) (u : Torus → ℝ) (x : Torus) (z : ℝ) :=
  q |z| / z * (u (x + (z:Torus)) - u x)

def fullGradient (δ : ℝ) (q : ℝ → ℝ) (u : Torus → ℝ) (x : Torus) :=
  ∫ z in (-δ)..δ, increment q u x z

/-- No principal value is required for an integrable ratio. -/
theorem full_eq (hd : 0 < δ) (hq : IntegrableOn (fun z => q z / z) (Ioo (0:ℝ) δ))
    (hu : Continuous u) (x : Torus) :
    IntervalIntegrable (increment q u x) volume (-δ) δ ∧
    fullGradient δ q u x = realGradient δ q u x := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le hd.le).mp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).mpr hq)
  have ip : IntervalIntegrable (increment q u x) volume 0 δ := by
    have hc : Continuous (fun z : ℝ => u (x+(z:Torus)) - u x) := by fun_prop
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le]
    apply ((h.mul_continuousOn hc.continuousOn isCompact_Icc).mono_set
      Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro z hz
    simp only [increment,abs_of_pos hz.1]
  let r := fun z => increment q u x (-z)
  have ir : IntervalIntegrable r volume 0 δ := by
    have hc : Continuous (fun z : ℝ => u x - u (x-(z:Torus))) := by fun_prop
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le]
    apply ((h.mul_continuousOn hc.continuousOn isCompact_Icc).mono_set
      Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro z hz
    simp only [r,increment,abs_neg,abs_of_pos hz.1,div_neg,AddCircle.coe_neg,sub_eq_add_neg]
    ring
  have im : IntervalIntegrable (increment q u x) volume (-δ) 0 := by
    simpa [r] using (ir.comp_sub_left 0).symm
  have ie : (∫ z in (0:ℝ)..δ, r z) = ∫ z in (-δ)..0, increment q u x z := by
    rw [show r = fun z => increment q u x (-z) from rfl, intervalIntegral.integral_comp_neg,
      neg_zero]
  refine ⟨im.trans ip,?_⟩
  rw [fullGradient,← intervalIntegral.integral_add_adjacent_intervals im ip,← ie,
    ← intervalIntegral.integral_add ir ip, intervalIntegral.integral_of_le hd.le, realGradient]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  simp only [r,increment,abs_neg,abs_of_pos hz.1,div_neg,AddCircle.coe_neg,sub_eq_add_neg]
  ring

lemma cosine_smooth (n : ℤ) (j : ℕ) :
    ContDiff ℝ j (fun t : ℝ => cosine n (t:Torus)) := by
  have h : (fun t : ℝ => cosine n (t:Torus)) =
      fun t : ℝ => Real.cos (2 * π * n * t) := by
    funext t
    rw [cosine,wave_phase]
    simp only [frequency,div_one,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  rw [h]
  fun_prop

def energy (δ : ℝ) (q : ℝ → ℝ) (u : Torus → ℝ) :=
  ∫ x, fullGradient δ q u x ^ 2 ∂haarAddCircle

lemma cosine_bound (hd : 0 < δ) (hq : IntegrableOn (fun z => q z / z) (Ioo (0:ℝ) δ))
    {n : ℤ} (hn : n ≠ 0) :
    Continuous (fullGradient δ q (cosine n)) ∧
      energy δ q (cosine n) = factor δ q n ^ 2 / 2 := by
  have he : fullGradient δ q (cosine n) = realGradient δ q (cosine n) :=
    funext fun x => (full_eq hd hq (cosine_continuous n) x).2
  constructor
  · rw [he, show realGradient δ q (cosine n) = fun x => -factor δ q n * sine n x
      from funext (cosine_gradient δ q n)]
    exact continuous_const.mul (Complex.continuous_im.comp (AddCircle.fourier n).continuous)
  · rw [energy,he]
    exact cosine_energy hn _ _

-- claim: P6-result-4@1
/-- For each proposed lower bound in (5.1), there are arbitrarily high
smooth real frequencies with zero mean and squared L² norm 1/2 violating
it. The full integral is absolutely convergent at every point. -/
theorem highFrequency (hd : 0 < δ)
    (hq : IntegrableOn (fun z => scaled ρ δ z / z) (Ioo (0:ℝ) δ)) :
    Tendsto (fun n : ℕ => factor δ (scaled ρ δ) n) atTop (𝓝 0) ∧
    ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      let u := cosine n
      (∀ j : ℕ, ContDiff ℝ j (fun r : ℝ => u (r:Torus))) ∧
      (∀ x, IntervalIntegrable (increment (scaled ρ δ) u x) volume (-δ) δ) ∧
      Continuous (fullGradient δ (scaled ρ δ) u) ∧
      (∫ x, u x ∂haarAddCircle) = 0 ∧
      (∫ x, u x ^ 2 ∂haarAddCircle) = 1/2 ∧
      energy δ (scaled ρ δ) u < c * ∫ x, u x ^ 2 ∂haarAddCircle := by
  have ht := (highFrequencyLoss (hq.congr_set_ae Ioo_ae_eq_Ioc.symm)).1
  refine ⟨ht,fun c hc N => ?_⟩
  have he : Tendsto (fun n : ℕ => factor δ (scaled ρ δ) n ^ 2 / 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div] using (ht.pow 2).div_const 2
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop N).and
    (he.eventually (gt_mem_nhds (show (0:ℝ) < c * (1/2) by positivity)))).exists
  have hn' : (n:ℤ) ≠ 0 := by omega
  obtain ⟨hC,hE⟩ := cosine_bound hd hq hn'
  refine ⟨n,hn,cosine_smooth _,fun x => (full_eq hd hq (cosine_continuous _) x).1,
    hC,cosine_mean hn',(trig_mass hn').1,?_⟩
  rw [hE,(trig_mass hn').1]
  exact hs

#print axioms full_eq
#print axioms highFrequency

end NonLocalLib.Application.P6.Scaling
