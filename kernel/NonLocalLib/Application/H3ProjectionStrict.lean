module

public import NonLocalLib.Application.H3Projection
public import NonLocalLib.Kernel.EventualSubspace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H3 · Full operator scaling precludes lattice projections

If a fixed frequency has unit modulus, its phase is deterministic at all
times. Along a subsequence of shrinking dilations the phase unwraps near
zero almost surely. Stabilization in finite dimension would put the unit
law on a proper affine hyperplane.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Projection

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open Kinetic Orbit ProbabilityTheory
open Real

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {β t : ℝ}

namespace Motion
variable [FiniteDimensional ℝ E] (h : Motion P A) {v : Freq E} {z : ℂ}
include h

omit h [FiniteDimensional ℝ E] in
theorem phase {r : ℝ} {R : E ≃L[ℝ] E}
    (hs : ∀ y > 0, fourierTime P A (coord v) y = Complex.exp (-z*y))
    (he : IdentDistrib (fun ω => A ω r) (fun ω => R (A ω 1)) P P)
    (hr : 0 < r) (hz : z.re ≤ 0) :
    ∀ᵐ ω ∂P, Complex.exp (-Complex.I*(v (R (A ω 1)):ℂ)) = Complex.exp (-z*r) := by
  have hw : Measurable (wave (coord v)) := by
    have : Continuous (coord v) := v.continuous
    unfold wave
    fun_prop
  have hb : ∀ᵐ ω ∂P, ‖wave (coord v) (R (A ω 1))‖ ≤ 1 :=
    Eventually.of_forall fun _ => (wave_norm _ _).le
  have ee : (∫ ω, wave (coord v) (R (A ω 1)) ∂P) = Complex.exp (-z*r) := by
    refine (he.comp hw).integral_eq.symm.trans ?_
    rw [← hs _ hr,fourierTime,max_eq_left hr.le]
    rfl
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const hb with eq|lt
  · filter_upwards [eq] with ω hw'
    rw [← ee]
    simp only [average_eq_integral,Function.const_apply] at hw'
    exact hw'
  simp only [ee,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,probReal_univ,mul_one] at lt
  exact ((Real.exp_lt_one_iff.mp lt).not_ge (mul_nonneg (neg_nonneg.mpr hz) hr.le)).elim

theorem strict (hv : v ≠ 0)
    (hs : ∀ y > 0, fourierTime P A (coord v) y = Complex.exp (-z*y)) : 0 < z.re := by
  by_contra! hz
  let s := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hp (n) : 0 < s n := by unfold s; positivity
  have ht : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hp⟩
  choose R he using fun n => h.stretch (hp n)
  obtain ⟨m,hm,hc⟩ := (h.contract ht he).exists_seq_tendsto_ae
  let Y (ω : Ω) := (A ω 1,(1:ℝ))
  let L (i : ℕ) : E × ℝ →ₗ[ℝ] ℝ :=
    ((transpose (R (m i)) v).toLinearMap.comp (LinearMap.fst ℝ E ℝ)) -
      (z.im*s (m i)) • LinearMap.snd ℝ E ℝ
  have ha : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, L i (Y ω) = 0 := by
    filter_upwards [hc,ae_all_iff.mpr (fun i => phase hs (he (m i)) (hp _) hz)] with ω hω hw
    have ha : Tendsto (fun i => -Complex.I * (v (R (m i) (A ω 1)):ℂ)) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (v.continuous.continuousAt.tendsto.comp hω)).const_mul (-Complex.I)
    have hb : Tendsto (fun i => -z*(s (m i):ℂ)) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (ht.mono_right nhdsWithin_le_nhds |>.comp hm.tendsto_atTop)).const_mul (-z)
    have hu : ∀ᶠ w : ℂ in 𝓝 0, -π < w.im ∧ w.im < π :=
      Complex.continuous_im.continuousAt.tendsto.eventually
        (Ioo_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))
    filter_upwards [ha.eventually hu,hb.eventually hu] with i hi hj
    have e := congrArg Complex.im (Complex.exp_inj_of_neg_pi_lt_of_le_pi
      hi.1 hi.2.le hj.1 hj.2.le (hw i))
    change v (R (m i) (A ω 1)) - (z.im*s (m i))*1 = 0
    simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_im,
      Complex.I_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add] at e
    linarith
  obtain ⟨i,hi⟩ := EventualSubspace.common ha
  apply h.full (transpose (R (m i)) v) ((map_ne_zero_iff _ (transpose _).injective).mpr hv)
    (z.im*s (m i))
  filter_upwards [hi] with ω hω
  change (transpose (R (m i)) v) (A ω 1) - (z.im*s (m i))*1 = 0 at hω
  rwa [mul_one,sub_eq_zero] at hω

#print axioms strict
end Motion

end NonLocalLib.Application.H3.Projection
