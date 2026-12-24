module

public import NonLocalLib.Application.S15JumpEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · Uniqueness for the periodic integral equation

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

Locally integrable solutions are allowed to jump. The difference of
two solutions equals its own moving average, hence is continuous. Its
maximum propagates across the interval and zero mean fixes the constant.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

lemma propagate {u : ℝ → ℝ} (hδ : 0 < δ) (hc : Continuous u)
    (he : ∀ t, u t = average δ u t) (t : ℝ) (hm : ∀ x, u x ≤ u t) :
    ∀ z ∈ Ioo (-δ) δ, u (t+z) = u t := by
  let g (z) := u t - u (t+z)
  have hg : Continuous g := continuous_const.sub (hc.comp (continuous_const.add continuous_id))
  have hn (z) : 0 ≤ g z := sub_nonneg.mpr (hm _)
  have hz : (∫ z in Icc (-δ) δ, g z) = 0 := by
    have hL : IntegrableOn (fun z => u (t+z)) (Icc (-δ) δ) volume :=
      (hc.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
    unfold g
    rw [integral_sub (integrable_const _) hL, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc,max_eq_left (by linarith)]
    have hs := he t
    rw [average,eq_div_iff (by positivity)] at hs
    linarith
  have hae : g =ᵐ[volume.restrict (Icc (-δ) δ)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn)
      (hg.continuousOn.integrableOn_compact isCompact_Icc)).mp hz
  intro z hz'
  by_contra hn'
  let E := Ioo (-δ) δ ∩ {y | 0 < g y}
  have ho : IsOpen E := isOpen_Ioo.inter (isOpen_lt continuous_const hg)
  have hpos := ho.measure_pos volume ⟨z,hz', sub_pos.mpr ((hm _).lt_of_ne hn')⟩
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc] at hae
  refine hpos.ne' (measure_mono_null ?_ hae)
  intro y hy
  exact ⟨hy.2.ne', Ioo_subset_Icc_self hy.1⟩

lemma harmonic_constant {u : ℝ → ℝ} (hδ : 0 < δ) (hc : Continuous u)
    (hp : Function.Periodic u (2*π)) (he : ∀ t, u t = average δ u t) :
    ∃ c, ∀ t, u t = c := by
  have hx : 0 < 2*π := by positivity
  obtain ⟨z,_,hz⟩ := (isCompact_Icc (a := 0) (b := 0 + 2*π)).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) hc.continuousOn
  have hm (x) : u x ≤ u z := by
    obtain ⟨y,hy,he'⟩ := hp.exists_mem_Ico hx x 0
    exact he'.trans_le (hz (Ico_subset_Icc_self hy))
  let E := {x | u x = u z}
  have ho : IsOpen E := by
    rw [Metric.isOpen_iff]
    intro x hx'
    have hx : u x = u z := hx'
    refine ⟨δ,hδ,?_⟩
    intro y hy
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
    have ht := propagate hδ hc he x (fun v => (hm v).trans_eq hx.symm) (y-x) hy
    rw [add_sub_cancel] at ht
    exact ht.trans hx
  have hfull : E = univ :=
    IsClopen.eq_univ ⟨isClosed_eq hc continuous_const,ho⟩ ⟨z,rfl⟩
  exact ⟨u z, fun t => show t ∈ E by rw [hfull]; exact mem_univ _⟩

structure Solves (δ C : ℝ) (u : ℝ → ℝ) : Prop where
  periodic : Function.Periodic u (2*π)
  integrable : ∀ a b, IntervalIntegrable u volume a b
  centered : (∫ t in Icc (-π) π, u t) = 0
  equation : ∀ t, diffusion δ C u t = forcing t

lemma solves (hδ : 0 < δ) (hC : 0 < C) : Solves δ C (solution δ C) := by
  refine ⟨solution_periodic hδ hC, ?_, mean_zero hδ hC,exact_equation hδ hC⟩
  intro a b
  have hi (x y : ℝ) (h : x ≤ y) : IntervalIntegrable (solution δ C) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h]
    simpa only [zero_add] using solution_integrable hδ hC x y 0
  rcases le_total a b with h|h
  · exact hi a b h
  · exact (hi b a h).symm

lemma Solves.shift {u : ℝ → ℝ} (hu : Solves δ C u) (hδ : 0 < δ) (t : ℝ) :
    IntegrableOn (fun z => u (t+z)) (Icc (-δ) δ) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hδ.le)]
  have h := (hu.integrable (-δ+t) (δ+t)).comp_add_left t
  simpa only [add_sub_cancel_right] using h

lemma Solves.unique {u v : ℝ → ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hu : Solves δ C u) (hv : Solves δ C v) : u = v := by
  let w := fun t => u t - v t
  have hp : Function.Periodic w (2*π) := fun x => by
    unfold w
    rw [hu.periodic x,hv.periodic x]
  have he (t) : w t = average δ w t := by
    have hs := (hu.equation t).trans (hv.equation t).symm
    unfold diffusion average at hs
    have he' := mul_left_cancel₀ hC.ne' hs
    unfold average w
    rw [integral_sub (hu.shift hδ t) (hv.shift hδ t),sub_div]
    linarith
  have hc : Continuous w := (continuous_average hδ
    (fun a b => (hu.integrable a b).sub (hv.integrable a b))).congr (fun x => (he x).symm)
  obtain ⟨c,hc'⟩ := harmonic_constant hδ hc hp he
  have hz : (∫ t in Icc (-π) π, w t) = 0 := by
    have hi := intervalIntegrable_iff_integrableOn_Icc_of_le
      (μ := (volume : Measure ℝ)) (f := u) (neg_le_self pi_pos.le)
    have hj := intervalIntegrable_iff_integrableOn_Icc_of_le
      (μ := (volume : Measure ℝ)) (f := v) (neg_le_self pi_pos.le)
    unfold w
    rw [integral_sub (hi.mp (hu.integrable _ _)) (hj.mp (hv.integrable _ _)),
      hu.centered,hv.centered,sub_zero]
  rw [funext (show ∀ t, w t = (fun _ => c) t from hc'), setIntegral_const,
    smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith [pi_pos])] at hz
  have hc₀ := (mul_eq_zero.mp hz).resolve_left (by linarith [pi_pos])
  exact funext (fun t => sub_eq_zero.mp ((hc' t).trans hc₀))

#print axioms solves
#print axioms Solves.unique

end NonLocalLib.Application.S15.FourierJump
