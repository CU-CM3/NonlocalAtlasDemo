module

public import NonLocalLib.Kernel.Delay
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consequences of an ordered pair of time translates

The profile is allowed to vanish. Only the relative-error result in
Delay needs strict positivity. The 1/t rate has a nonzero asymptotic
coefficient for every nonzero delay and positive exponent.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Delay

open Real Filter Topology MeasureTheory
variable {β d t m : ℝ}

theorem sharp (β : ℝ) (hd : 0 ≤ d) :
    Tendsto (fun t => t * (1-ratio β d t)) atTop (𝓝 (β*d)) := by
  let f : ℝ → ℝ := fun x => 1-(1+d*x)^(-β)
  have h : HasDerivAt (fun x => 1 + d*x) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul d).const_add 1
  have derivF : HasDerivAt f (β*d) 0 := by
    have h' := (h.rpow_const (p := -β) (Or.inl (by norm_num))).const_sub 1
    simp only [mul_zero,add_zero,one_rpow,mul_one,mul_neg,neg_neg] at h'
    rwa [mul_comm β d]
  have lim := (hasDerivAt_iff_tendsto_slope.mp derivF).mono_left (nhdsGT_le_nhdsNE 0)
  apply (lim.comp tendsto_inv_atTop_nhdsGT_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have h0 : f 0 = 0 := by simp [f]
  rw [Function.comp_apply,slope_def_field,h0,sub_zero,sub_zero,div_inv_eq_mul,translate ht hd]
  unfold f
  rw [div_eq_mul_inv,rpow_neg (by positivity),mul_comm]

variable {X : Type*} {U u : ℝ → X → ℝ} {S : X → ℝ}

theorem separation (hm : 1 < m)
    (scale : ∀ k t : ℝ, 0 < k → 0 < t → ∀ x, U t x = k * U (k^(m-1)*t) x)
    (ht : 0 < t) (x : X) :
    U t x = value (m-1)⁻¹ (U 1 x) t := by
  have he : ((t⁻¹)^((m-1)⁻¹))^(m-1) = t⁻¹ :=
    rpow_inv_rpow (by positivity) (sub_pos.mpr hm).ne'
  have h := scale (t⁻¹^((m-1)⁻¹)) t (by positivity) ht x
  rw [he,inv_mul_cancel₀ ht.ne',inv_rpow ht.le,mul_comm,← div_eq_mul_inv] at h
  exact h

def bracket (β d : ℝ) (S : X → ℝ) (u : ℝ → X → ℝ) (t : ℝ) :=
  ∀ x, value β (S x) (t+d) ≤ u t x ∧ u t x ≤ value β (S x) t

def coefficient (β d : ℝ) := 2 * β * (d+2^β)

theorem uniform (hd : 0 ≤ d) (hb : 0 ≤ β) {B : ℝ} (pos : ∀ x, 0 ≤ S x)
    (bound : ∀ x, S x ≤ B) (cmp : ∀ᶠ t in atTop, bracket β d S u t) :
    TendstoUniformly (fun t x => (1+t)^β * u t x) S atTop := by
  have ht : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left zero_le_one) tendsto_id
  have lim : Tendsto (fun t : ℝ => coefficient β d * exp (-log (1+t)) * B) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      (((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_log_atTop.comp ht)).const_mul
        (coefficient β d)).mul_const B)
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  filter_upwards [cmp,eventually_ge_atTop (1:ℝ),lim.eventually (gt_mem_nhds he)]
    with t h ht' he' x
  rw [Real.dist_eq,abs_sub_comm]
  apply (shifted ht' hd hb (pos x) (h x).1 (h x).2).trans_lt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bound x) (by positivity)) he'

variable [MeasurableSpace X] {μ : Measure X}

theorem logarithmic (ht : 1 ≤ t) (hd : 0 ≤ d) (hb : 0 ≤ β)
    (pos : ∀ x, 0 ≤ S x) (hi : Integrable S μ) (hj : Integrable (u t) μ)
    (cmp : bracket β d S u t) :
    (∫ x, |(1+t)^β * u t x - S x| ∂μ) ≤
      (coefficient β d * (∫ x, S x ∂μ)) * exp (-log (1+t)) := by
  calc
    _ ≤ ∫ x, (coefficient β d * exp (-log (1+t))) * S x ∂μ :=
      integral_mono (((hj.const_mul _).sub hi).abs) (hi.const_mul _)
        fun x => shifted ht hd hb (pos x) (cmp x).1 (cmp x).2
    _ = _ := by rw [integral_const_mul]; ring

end NonLocalLib.Kernel.Delay
