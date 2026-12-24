module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10EndpointDual
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

open Derivative NonLocalLib.Kernel.LocalFatou

variable {p q : ℝ} {f : Space n → ℝ} {D : VectorMeasure (Space n) (Space n)}

theorem unitInterp (hf : AEStronglyMeasurable f volume) (hq : 1 ≤ q) (hq' : q ≤ p)
    (hb : eLpNorm f 1 volume + eLpNorm f (ENNReal.ofReal p) volume ≤ 1) :
    eLpNorm f (ENNReal.ofReal q) volume ≤ 1 := by
  have hp : 0 < p := by linarith
  have hq₀ : 0 < q := by linarith
  have h₁ : (∫⁻ x, ‖f x‖ₑ ^ p) = eLpNorm f (ENNReal.ofReal p) volume ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf,ENNReal.toReal_ofReal hp.le,one_div,ENNReal.rpow_inv_rpow hp.ne']
  have h₂ : (∫⁻ x, ‖f x‖ₑ ^ q) ≤ 1 := by
    have he (x) : ‖f x‖ₑ ^ q ≤ ‖f x‖ₑ + ‖f x‖ₑ ^ p := by
      rcases le_total ‖f x‖ₑ 1 with h|h
      · have ht := ENNReal.rpow_le_rpow_of_exponent_ge h hq
        rw [ENNReal.rpow_one] at ht
        exact ht.trans (le_add_of_nonneg_right bot_le)
      exact (ENNReal.rpow_le_rpow_of_exponent_le h hq').trans (le_add_of_nonneg_left bot_le)
    refine (lintegral_mono he).trans ?_
    rw [lintegral_add_left' hf.eNorm,← eLpNorm_one_eq_lintegral_eNorm hf,h₁]
    have h : eLpNorm f (ENNReal.ofReal p) volume ≤ 1 :=
      (le_add_of_nonneg_left bot_le).trans hb
    have h' := ENNReal.rpow_le_rpow_of_exponent_ge h (hq.trans hq')
    rw [ENNReal.rpow_one] at h'
    exact (add_le_add le_rfl h').trans hb
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq₀).ne'
    ENNReal.ofReal_ne_top hf,ENNReal.toReal_ofReal hq₀.le]
  exact (ENNReal.rpow_le_rpow h₂ (by positivity)).trans_eq (ENNReal.one_rpow _)

theorem rangeInterp (hf : Integrable f) (hp : MemLp f (ENNReal.ofReal p) volume)
    (hq : 1 ≤ q) (hq' : q ≤ p) :
    eLpNorm f (ENNReal.ofReal q) volume ≤ eLpNorm f 1 volume + eLpNorm f (ENNReal.ofReal p) volume := by
  let A := eLpNorm f 1 volume + eLpNorm f (ENNReal.ofReal p) volume
  have ha : A ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨(memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne,hp.eLpNorm_lt_top.ne⟩
  by_cases h : A = 0
  · have h' : eLpNorm f 1 volume = 0 := le_antisymm
      ((le_add_of_nonneg_right bot_le).trans_eq h) bot_le
    rw [eLpNorm_eq_zero_of_ae_zero ((eLpNorm_eq_zero_iff one_ne_zero).mp h')]
    exact bot_le
  let a := A.toReal⁻¹
  have he : ‖a‖ₑ = A⁻¹ := by
    rw [Real.eNorm_eq_ofReal (by unfold a; positivity)]
    unfold a
    rw [← ENNReal.toReal_inv,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h)]
  have hb : eLpNorm (a • f) 1 volume + eLpNorm (a • f) (ENNReal.ofReal p) volume = 1 := by
    rw [eLpNorm_const_smul,eLpNorm_const_smul,he,← mul_add]
    exact ENNReal.inv_mul_cancel h ha
  have hh := unitInterp (f:=a • f) (aestronglyMeasurable_const.smul hf.1) hq hq' hb.le
  rw [eLpNorm_const_smul,he] at hh
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.mpr ha)
    (ENNReal.inv_ne_top.mpr h)).mp
  exact hh.trans_eq (ENNReal.inv_mul_cancel h ha).symm

#print axioms rangeInterp

theorem endpointPass [NeZero n] (hn : 2 ≤ n) (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hD : Polar s f D) :
    eLpNorm f (ENNReal.ofReal (critical n s)) volume ≤
      ENNReal.ofReal (endpointConstant n s * D.variation.real univ) := by
  obtain ⟨u,hu,ht,hv⟩ := strictCompact hs hs' hf (boundedTests hD).1
  have h₁ : L1On volume u f := by
    have hh := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at hh
    apply hh.congr'
    filter_upwards with i
    have hi := (hu i).2.2.1
    rw [eLpNorm_one_eq_lintegral_eNorm (hi.sub hf).1]
    exact (congrArg ENNReal.ofReal (integral_norm_eq_lintegral_eNorm (hi.sub hf).1)).trans
      (ENNReal.ofReal_toReal (hi.sub hf).2.ne)
  rw [← globalMass hD]
  apply endpointOfStrict hn hs' f hf u (fun i => (hu i).1.continuous.measurable) h₁ hv
  intro i
  have h := smoothRep hs hs' (hu i).1 (hu i).2.1
  have hi := polarOfRepresentation h
  rw [globalMass hi,← massGradient hs hs' (hu i).1 (hu i).2.1 hi]
  exact endpointSmooth hn hs hs' (hu i).1 (hu i).2.1

-- claim: C10-t3-9@1
/-- Theorem 3.9, p. 18. In dimensions n ≥ 2 the critical Lᵖ norm,
p = n/(n-s), is controlled by the total fractional variation alone.
The remaining Lᵠ norms are bounded linearly by the full BV^s norm.
The argument uses the ordinary primitive of the fractional gradient,
its exact recovery formula, estimates on translated level sets, and
strict approximation. -/
theorem endpointBV (hn : 2 ≤ n) (hs : 0 < s) (hs' : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℝ, Integrable f → BddAbove (tests s f) →
      ∃ D, Polar s f D ∧
        eLpNorm f (ENNReal.ofReal ((n:ℝ)/((n:ℝ)-s))) volume ≤
          ENNReal.ofReal (C * D.variation.real univ) ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ (n:ℝ)/((n:ℝ)-s) →
          MemLp f (ENNReal.ofReal q) volume ∧
          eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal ((1+C) * BVnorm f D) := by
  let _ : NeZero n := ⟨by omega⟩
  have hN := normPos n (by linarith : -1 < -s) (by linarith : -s < 1)
  have hK := layerConstantPos (n:=n) (sub_pos.mpr hs') (criticalBalance hn hs hs').2.1
  have h₀ := sub_pos.mpr hs'
  let C := endpointConstant n s
  have hC : 0 < C := by unfold C endpointConstant; positivity
  refine ⟨C,hC,?_⟩
  intro f hf hb
  obtain ⟨D,hD,_⟩ := uniqueDerivative hs hs' hf hb
  have he := endpointPass hn hs hs' hf hD
  have hp : MemLp f (ENNReal.ofReal (critical n s)) volume :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr
      (zero_lt_one.trans (criticalBalance hn hs hs').1))).mpr (he.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨D,hD,he,?_⟩
  intro q hq hq'
  have hl : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
  have hd : 0 ≤ D.variation.real univ := ENNReal.toReal_nonneg
  have hh : eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal ((1+C) * BVnorm f D) := by
    refine (rangeInterp hf hp hq hq').trans ((add_le_add le_rfl he).trans ?_)
    have hL : eLpNorm f 1 volume = ENNReal.ofReal (∫ x, ‖f x‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf.1,integral_norm_eq_lintegral_eNorm hf.1,
        ENNReal.ofReal_toReal hf.2.ne]
    rw [hL,← ENNReal.ofReal_add hl (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold BVnorm
    change (∫ x, ‖f x‖) + C * D.variation.real univ ≤ _
    nlinarith
  exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr
    (zero_lt_one.trans_le hq))).mpr (hh.trans_lt ENNReal.ofReal_lt_top),hh⟩

#print axioms endpointBV

end Inversion

end NonLocalLib.Application.C10
