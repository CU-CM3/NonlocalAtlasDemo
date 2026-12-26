module

public import NonLocalLib.Application.H9ContinueVolterraLine
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
/-!
# H9 · Laplace transform of a power on the entire right half-plane
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

def rawWeight (p : ℝ) (z : ℂ) (s : ℝ) :=
  (↑(s^(p-1)) : ℂ) * exp (-(z*s))

def scalarMode (p : ℝ) (z : ℂ) := z^((-p:ℝ):ℂ)

theorem raw_meas (p : ℝ) (z : ℂ) :
    AEStronglyMeasurable (rawWeight p z) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.mul ?_ (by fun_prop)
  exact continuous_ofReal.comp_continuousOn
    (continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_gt hx)))

theorem raw_norm (p : ℝ) (z : ℂ) (hs : 0 < s) :
    ‖rawWeight p z s‖ = s^(p-1) * Real.exp (-z.re * s) := by
  rw [rawWeight,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hs.le _),norm_exp,neg_re,mul_re,ofReal_im,
    ofReal_re,mul_zero,sub_zero,neg_mul]

theorem raw_integrable (hp : 0 < p) (hz : 0 < z.re) :
    IntegrableOn (rawWeight p z) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => t^(p-1) * Real.exp (-z.re*t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < p-1 by linarith) zero_lt_one hz
  apply hi.mono' (raw_meas p z)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact (raw_norm _ _ ht).le

theorem raw_holomorphic (hp : 0 < p) :
    DifferentiableOn ℂ (fun z => ∫ s in Ioi 0, rawWeight p z s) {z | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  have hs : {w : ℂ | z.re/2 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp; linarith)
  have hi : IntegrableOn (fun t : ℝ => t^p * Real.exp (-(z.re/2)*t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < p by linarith) zero_lt_one (half_pos hz)
  have hm : AEStronglyMeasurable (fun t : ℝ => rawWeight p z t * (-(t:ℂ)))
      (volume.restrict (Ioi 0)) :=
    (raw_meas p z).mul ((continuous_ofReal.neg).aestronglyMeasurable)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := rawWeight p) (F' := fun w s => rawWeight p w s * (-(s:ℂ)))
    hs (Eventually.of_forall (raw_meas p)) (raw_integrable hp hz) hm ?_ hi ?_
  · exact hh.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    intro w hw
    change 0 < t at ht
    change z.re/2 < w.re at hw
    rw [Complex.norm_mul,raw_norm p w ht,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht,mul_right_comm,← Real.rpow_add_one ht.ne',sub_add_cancel]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) ht.le)) (Real.rpow_nonneg ht.le _)
  · filter_upwards with t
    intro w _
    convert (((hasDerivAt_id' w).mul_const (t:ℂ)).neg.cexp).const_mul (↑(t^(p-1)):ℂ)
      using 1
    · rfl
    simp only [rawWeight,Pi.neg_apply,one_mul,mul_assoc]

theorem raw_real (hp : 0 < p) (hr : 0 < r) :
    (∫ s in Ioi 0, rawWeight p (r:ℂ) s) = scalarMode p r * Real.Gamma p := by
  have he : rawWeight p (r:ℂ) =
      fun s : ℝ => ((s^(p-1) * Real.exp (-(r*s)) : ℝ):ℂ) := by
    ext s
    simp [rawWeight,ofReal_exp]
  rw [he,integral_complex_ofReal,Real.integral_rpow_mul_exp_neg_mul_Ioi hp hr,ofReal_mul,
    scalarMode,← Complex.ofReal_cpow hr.le,Real.rpow_neg hr.le,one_div,Real.inv_rpow hr.le]

theorem raw_laplace (hp : 0 < p) (hz : 0 < z.re) :
    (∫ s in Ioi 0, rawWeight p z s) = scalarMode p z * Real.Gamma p := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hg : DifferentiableOn ℂ (fun w => scalarMode p w * Real.Gamma p)
      {w | 0 < w.re} :=
    ((power_diff (-p)).mono (fun _ hw => Or.inl hw)).mul_const _
  have ht : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (ne_of_gt (show 1 < r from hr))
  refine (raw_holomorphic hp).analyticOnNhd ho |>.eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := (1:ℂ)) (by simp) (ht.frequently ?_) hz
  exact ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (1:ℝ)))).frequently.mono fun r hr =>
    raw_real hp (zero_lt_one.trans hr))

#print axioms raw_laplace

end NonLocalLib.Application.H9Continue
