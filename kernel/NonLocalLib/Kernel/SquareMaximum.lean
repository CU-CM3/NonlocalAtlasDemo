module

public import NonLocalLib.Kernel.SquareRates
public import NonLocalLib.Kernel.RayleighFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A maximum principle in L²

Test at a peak time against the positive part at that one time.
Only the L² trajectory is differentiated. Representatives at
different times need not share a common exceptional set.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SquareOrder

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem left_derivative {f : ℝ → ℝ} {t T a : ℝ} (ht : t ∈ Ioc 0 T)
    (hm : IsMaxOn f (Icc 0 T) t) (hd : HasDerivAt f a t) : 0 ≤ a := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)] with r hr hr'
  have hr0 : 0 < r := hr'
  have hrt : r < t := hr
  have hfr : f r ≤ f t := hm ⟨hr0.le,hrt.le.trans ht.2⟩
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hfr) (sub_nonpos.mpr hrt.le)

theorem contact (z : Lp ℝ 2 μ) :
    ⟪z, Lp.posPart z⟫ = ‖Lp.posPart z‖ * ‖Lp.posPart z‖ := by
  rw [← sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart z] with x hx
  rw [Real.inner_apply,Real.inner_apply,hx]
  rcases le_total 0 (z x) with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h,mul_zero,mul_zero]

theorem majorize (v z : Lp ℝ 2 μ) :
    ⟪v,Lp.posPart z⟫ ≤ ‖Lp.posPart v‖ * ‖Lp.posPart z‖ := by
  refine le_trans (b := ⟪Lp.posPart v,Lp.posPart z⟫) ?_
    ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _))
  rw [L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
  filter_upwards [Lp.coeFn_posPart v,Lp.coeFn_posPart z] with x hx hy
  simp only [Real.inner_apply,hx,hy]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_right _ _)

theorem dissipation {v z : Lp ℝ 2 μ} (h : ∀ᵐ x ∂μ, 0 < z x → v x ≤ 0) :
    ⟪v,Lp.posPart z⟫ ≤ 0 := by
  rw [L2.inner_def]
  apply integral_nonpos_of_ae
  filter_upwards [Lp.coeFn_posPart z,h] with x hx hv
  change ⟪v x,Lp.posPart z x⟫ ≤ 0
  rw [Real.inner_apply,hx]
  rcases lt_or_ge 0 (z x) with hp|hp
  · exact mul_nonpos_of_nonpos_of_nonneg (hv hp) (le_max_right _ _)
  rw [max_eq_right hp,mul_zero]

theorem zero {v : Lp ℝ 2 μ} :
    ‖Lp.posPart v‖ = 0 ↔ ∀ᵐ x ∂μ, v x ≤ 0 := by
  rw [norm_eq_zero]
  constructor
  · intro h
    have hp := Lp.coeFn_posPart v
    rw [h] at hp
    filter_upwards [hp,Lp.coeFn_zero ℝ 2 μ] with x hx hy
    exact (le_max_left (v x) 0).trans_eq (hx.symm.trans hy)
  intro h
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart v,Lp.coeFn_zero ℝ 2 μ,h] with x hx hy hv
  rw [hx,max_eq_right hv,hy]
  rfl

theorem nonpositive {T : ℝ} {z : ℝ → Lp ℝ 2 μ} (hT : 0 ≤ T)
    (hc : ContinuousOn z (Icc 0 T)) (h0 : ∀ᵐ x ∂μ, z 0 x ≤ 0)
    (hd : ∀ t ∈ Ioc 0 T, ∃ v, HasDerivAt z v t ∧ ∀ᵐ x ∂μ, 0 < z t x → v x ≤ 0) :
    ∀ᵐ x ∂μ, z T x ≤ 0 := by
  let F := fun s => exp (-s)*‖Lp.posPart (z s)‖
  have hF : ContinuousOn F (Icc 0 T) :=
    (continuous_id'.neg.rexp.continuousOn).mul (Lp.continuous_posPart.comp_continuousOn hc).norm
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hF
  apply zero.mp
  by_contra h
  have h1 : 0 < F T := mul_pos (exp_pos _) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  have h2 : 0 < F t := h1.trans_le (hmax (right_mem_Icc.mpr hT))
  have h3 : t ∈ Ioc 0 T := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,ht.2⟩
    intro he
    simp [← he,F,zero.mpr h0] at h2
  let p := Lp.posPart (z t)
  have hp : 0 < ‖p‖ := pos_of_mul_pos_right h2 (exp_pos _).le
  let f := fun s => exp (-s)*⟪z s,p⟫
  have hm : IsMaxOn f (Icc 0 T) t := by
    intro s hs
    refine (mul_le_mul_of_nonneg_left (majorize (z s) (z t)) (exp_pos _).le).trans ?_
    unfold f p
    rw [contact,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hmax hs) hp.le
  obtain ⟨v,hv,hv'⟩ := hd t h3
  have hg := ((hasDerivAt_id' t).neg.exp).mul (hv.inner ℝ (hasDerivAt_const t p))
  have hq := left_derivative h3 hm hg
  rw [inner_zero_right,zero_add,show ⟪z t,p⟫ = ‖p‖*‖p‖ from contact _] at hq
  simp only [Pi.neg_apply] at hq
  have he : ⟪v,p⟫ ≤ 0 := dissipation hv'
  linarith [mul_nonpos_of_nonneg_of_nonpos (exp_pos (-t)).le he,
    mul_pos (exp_pos (-t)) (mul_pos hp hp)]

#print axioms nonpositive

end NonLocalLib.Kernel.SquareOrder
