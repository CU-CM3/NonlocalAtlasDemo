module

public import NonLocalLib.Application.C13PiolaMinor
public import NonLocalLib.Application.C10PotentialKernel
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Module
open NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Translation
open scoped RealInnerProductSpace NNReal ENNReal ContDiff Real

namespace NonLocalLib.Application.C13.Piola

variable {n k : ℕ} {s : ℝ}
local notation "E" => Space n
local notation "I" => Fin k
local notation "P" => Equiv.Perm (Fin k)


open NonLocalLib.Application.C10.Inversion

/-- Integration by parts at a single scale. The coefficient need
not have compact support, including in the order-one case. -/
theorem heat_pair [NeZero n] {t : ℝ} (ht : 0 < t) {f : E → ℝ} (h : Good f) (x v : E) :
    let lhs := fun z => heat t z * ((f (x+z)-f x) * ⟪v,z⟫)
    let rhs := fun z => heat t z * fderiv ℝ f (x+z) v
    Integrable lhs ∧ Integrable rhs ∧ (2*π*t) * (∫ z, lhs z) = ∫ z, rhs z := by
  intro lhs rhs
  let F := fun z : E => heat t z * ⟪z,v⟫
  let g := fun z => f (x+z) - f x
  have gc : ContDiff ℝ 1 g := (h.smooth.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have dg (z : E) : fderiv ℝ g z v = fderiv ℝ f (x+z) v := by
    unfold g
    rw [fderiv_sub_const,fderiv_comp_add_left]
  obtain ⟨B,b⟩ := h.bound
  obtain ⟨L,l⟩ := h.lip
  have gb (z) : ‖g z‖ ≤ 2*(B:ℝ) :=
    (norm_sub_le _ _).trans ((add_le_add (b _) (b _)).trans_eq (two_mul _).symm)
  have hi : Integrable F := by
    refine ((first (n:=n) ht).const_mul ‖v‖).mono' (by unfold F heat; fun_prop) ?_
    filter_upwards with z
    rw [show F z = _ from rfl,norm_mul,Gnorm,Real.norm_of_nonneg (by unfold heat; positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
      (show 0 ≤ heat t z by unfold heat; positivity)).trans_eq (by ring)
  have a : Integrable lhs := by
    apply (hi.norm.mul_const (2*(B:ℝ))).mono' ?_
    · filter_upwards with z
      rw [show lhs z = F z * g z by unfold lhs F g; rw [real_inner_comm v]; ring,norm_mul]
      exact mul_le_mul_of_nonneg_left (gb z) (norm_nonneg _)
    have cf := h.smooth.continuous
    unfold lhs heat
    fun_prop
  have H : Integrable (heat t (n:=n)) := by
    simpa only [Gnorm] using (integrableG n ht).norm
  have bc (z : E) : ‖fderiv ℝ f (x+z) v‖ ≤ (L:ℝ) * ‖v‖ :=
    ((fderiv ℝ f (x+z)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ l) (norm_nonneg _))
  have r : Integrable rhs := by
    have d := h.smooth.continuous_fderiv one_ne_zero
    have m : Continuous (fun z => fderiv ℝ f (x+z) v) :=
      (d.comp (continuous_const.add continuous_id)).clm_apply continuous_const
    apply (H.norm.mul_const ((L:ℝ) * ‖v‖)).mono' ((heatSmooth t).continuous.mul m).aestronglyMeasurable
    filter_upwards with z
    change ‖heat t z * fderiv ℝ f (x+z) v‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bc z) (norm_nonneg _)
  have fg : Integrable (fun z => heat t z * g z) := by
    apply (H.norm.mul_const (2*(B:ℝ))).mono'
      ((heatSmooth t).continuous.mul gc.continuous).aestronglyMeasurable
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (gb z) (norm_nonneg _)
  have eq (z : E) : fderiv ℝ (heat t) z v * g z = -(2*π*t) * lhs z := by
    rw [← ordinary,heatOrdinary]
    unfold lhs g
    rw [real_inner_comm v]
    ring
  have i : Integrable (fun z => fderiv ℝ (heat t) z v * g z) := by
    simp only [eq]
    exact a.const_mul _
  have j : Integrable (fun z => heat t z * fderiv ℝ g z v) := by simp only [dg]; exact r
  have p := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i j fg
    (fun z _ => (heatSmooth t).differentiable (by simp) z)
    (fun z _ => gc.differentiable one_ne_zero z)
  simp only [dg,eq,integral_neg,integral_const_mul,neg_mul,neg_neg] at p
  exact ⟨a,r,p.symm⟩

def row (f : I → E → ℝ) (v : I → E) (x : E) := ∑ j, f j x • v j

theorem good_row {f : I → E → ℝ} (h : ∀ j, Good (f j)) (v : I → E) :
    Good (row f v) :=
  good_sum _ (fun j => (h j).scale (v j))

theorem heat_row [NeZero n] {t : ℝ} (ht : 0 < t) {f : I → E → ℝ}
    (h : ∀ j, Good (f j)) (v : I → E) (x : E)
    (d : ∀ y, ∑ j, fderiv ℝ (f j) y (v j) = 0) :
    (∫ z, heat t z * ⟪row f v (x+z) - row f v x,z⟫) = 0 := by
  have eq (z) : heat t z * ⟪row f v (x+z) - row f v x,z⟫ =
      ∑ j, heat t z * ((f j (x+z) - f j x) * ⟪v j,z⟫) := by
    simp only [row,← Finset.sum_sub_distrib,← sub_smul,sum_inner,
      real_inner_smul_left,Finset.mul_sum]
  have e (j) := heat_pair ht (h j) x (v j)
  simp_rw [eq]
  rw [integral_finsetSum _ (fun j _ => (e j).1)]
  apply mul_left_cancel₀ (show 2*π*t ≠ 0 by positivity)
  rw [mul_zero,Finset.mul_sum]
  simp_rw [fun j => (e j).2.2]
  rw [← integral_finsetSum _ (fun j _ => (e j).2.1)]
  simp only [← Finset.mul_sum,d,mul_zero,integral_zero]

open Metric

theorem row_tail [NeZero n] (hs : 0 < s) (lt : s < 1) {r : ℝ} (hr : 0 < r)
    {φ : E → E} (hφ : Good φ) (x : E) :
    IntegrableOn (fun y => ‖φ x + φ y‖ / ‖x-y‖ ^ ((n:ℝ)+s)) (ball x r)ᶜ := by
  rw [translate_tail_iff]
  obtain ⟨B,h⟩ := hφ.bound
  have m : Measurable (fun z => ‖φ x + φ (x+z)‖ / ‖x-(x+z)‖ ^ ((n:ℝ)+s)) :=
    (measurable_const.add (hφ.smooth.continuous.measurable.comp
      (measurable_const.add measurable_id))).norm.div
        ((measurable_const.sub (measurable_const.add measurable_id)).norm.pow_const _)
  apply (Integrable.const_mul (Integrable.norm (tail_kernel (n:=n) hs lt hr)) (2*(B:ℝ))).mono'
    m.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity),sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,
    kernel_norm hs,mul_one_div]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    ((add_le_add (h _) (h _)).trans_eq (two_mul _).symm)) (by positivity)


theorem row_trace [NeZero n] (hs : 0 < s) (lt : s < 1)
    {φ : E → E} (h : Good φ) (x : E) :
    Integrable (trace (kernel 1 s) φ x) := by
  obtain ⟨B,b⟩ := h.bound
  obtain ⟨L,l⟩ := h.lip
  exact trace_integrable h.smooth.continuous.stronglyMeasurable (measurable_kernel _ _)
    (majorant_integrable hs lt 1 L (B:ℝ)) (majorizes zero_le_one hs l b) x

theorem row_pv [NeZero n] (hs : 0 < s) (lt : s < 1)
    {φ : E → E} (h : Good φ) (x : E) :
    Principal x (divRow s φ x) (-(divergence volume (kernel 1 s) φ x)) := by
  have t := row_trace hs lt h x
  constructor
  · intro r hr
    rw [translate_tail_iff]
    simp only [div_expand]
    exact (t.restrict.add (odd_pair hs lt hr (2 • φ x)).1).neg
  · apply (principal_of_integrable (0:E) t).2.neg.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨i,j⟩ := odd_pair hs lt (show 0 < r from hr) (2 • φ x)
    rw [translate_tail x]
    simp only [div_expand,integral_neg,integral_add t.restrict i,j,add_zero]


theorem kernel_scale (c s : ℝ) (z : E) :
    kernel c s z = c • kernel 1 s z := by
  simp only [kernel,one_mul,smul_smul,mul_assoc]

/-- For a bounded C¹ Lipschitz row with ordinary divergence zero, the
fractional divergence vanishes pointwise. Pair first at each Gaussian
scale, then integrate scales against the absolutely integrable trace. -/
theorem divergence_zero [NeZero n] (hs : 0 < s) (lt : s < 1) {f : I → E → ℝ}
    (h : ∀ j, Good (f j)) (v : I → E)
    (d : ∀ y, ∑ j, fderiv ℝ (f j) y (v j) = 0) (x : E) :
    divergence volume (kernel 1 s) (row f v) x = 0 := by
  let φ := row f v
  have hc : Continuous φ := (good_row h v).smooth.continuous
  let b := fun z => ⟪φ (x+z) - φ x,z⟫
  let c := C10.normalization n s
  have cp : 0 < c := normPos n (by linarith) lt
  have eq (z) : c * trace (kernel 1 s) φ x z = direct n s ‖z‖ * b z := by
    rw [trace,← real_inner_smul_right,← kernel_scale]
    unfold c b
    rw [kernelDirect,real_inner_smul_right]
  have i : Integrable (fun z => direct n s ‖z‖ * b z) :=
    ((row_trace hs lt (good_row h v) x).const_mul c).congr (ae_of_all _ eq)
  have m : Measurable b := by unfold b; fun_prop
  apply mul_left_cancel₀ cp.ne'
  rw [mul_zero,divergence,← integral_const_mul]
  change (∫ z, c * trace (kernel 1 s) φ x z) = _
  simp_rw [eq]
  rw [exchangeScalar (w:=mass n s) (by unfold mass; fun_prop) (fun t => massPos n lt)
    m i (fun z hz => mul_pos cp (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _))
    (fun _ => directValue (show -1 < s by linarith))]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  change mass n s t * (∫ z, heat t z * ⟪row f v (x+z) - row f v x,z⟫) = 0
  rw [heat_row (show 0 < t from ht) h v x d,mul_zero]

end NonLocalLib.Application.C13.Piola
