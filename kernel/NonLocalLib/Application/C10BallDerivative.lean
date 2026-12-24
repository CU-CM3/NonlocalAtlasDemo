module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10PairDerivative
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

variable {ψ : Space n → ℝ} {v : Space n}

def unitBall (n : ℕ) := ball (0:Space n) 1

theorem shiftedBall (v : Space n) (ψ : Space n → ℝ) :
    (∫ x in unitBall n, ψ (x+v)) = ∫ x in ball v 1, ψ x := by
  rw [unitBall,← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,
    ← integral_add_right_eq_self ((ball v 1).indicator ψ) v]
  apply integral_congr_ae
  filter_upwards with x
  simp [Set.indicator,Metric.mem_ball]

theorem ballVolume (v : Space n) {r : ℝ} (hr : 0 < r) :
    volume.real (ball v r) = r^n * volume.real (unitBall n) := by
  rw [Measure.real_def,volume.addHaar_ball_of_pos _ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), show Module.finrank ℝ (Space n) = n by simp [Space]]
  rfl

theorem ballLoss (hi : Integrable ψ) (hb : ∀ x, ‖ψ x‖ ≤ 1) (hv : ‖v‖ = 1)
    (ht : 0 < t) :
    ‖(∫ x in unitBall n, ψ (x + t • v)) - ∫ x in unitBall n, ψ x‖ ≤
      2 * (((1+t)^n - 1) * volume.real (unitBall n)) := by
  let B := ball (0:Space n) (1+t)
  have h (w : Space n) (hw : ‖w‖ ≤ t) :
      ‖(∫ x in B, ψ x) - ∫ x in ball w 1, ψ x‖ ≤
        ((1+t)^n - 1) * volume.real (unitBall n) := by
    have hs : ball w 1 ⊆ B := by
      intro x hx
      apply mem_ball.mpr
      exact (dist_triangle x w 0).trans_lt (add_lt_add_of_lt_of_le
        (mem_ball.mp hx) (by rw [dist_zero_right]; exact hw))
    have hf : volume B < ⊤ := measure_ball_lt_top
    rw [← setIntegral_sdiff measurableSet_ball hi.integrableOn hs]
    refine (norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt
      (measure_mono sdiff_subset) hf) (fun x _ => hb x)).trans_eq ?_
    rw [measureReal_sdiff hs measurableSet_ball hf.ne,show B = ball _ _ by rfl,
      ballVolume _ (by linarith : 0 < 1+t),ballVolume w one_pos,one_pow]
    ring
  rw [shiftedBall,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ x in B, ψ x) _).trans ?_
  rw [norm_sub_rev]
  exact add_le_add (h _ (by rw [norm_smul,Real.norm_of_nonneg ht.le,hv,mul_one]))
    (h 0 (by simpa using ht.le))

theorem ballDerivative (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space n) :
    Tendsto (fun t : ℝ => t⁻¹ * ((∫ x in unitBall n, ψ (x+t • v)) -
        ∫ x in unitBall n, ψ x)) (𝓝[>] 0) (𝓝 (∫ x in unitBall n, ordinary ψ v x)) := by
  let μ := volume.restrict (unitBall n)
  let F := fun t : ℝ => fun x => t⁻¹ * (ψ (x+t • v)-ψ x)
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  have hi : Integrable ψ := hd.continuous.integrable_of_hasCompactSupport hc
  have ht : Tendsto (fun t => ∫ x, F t x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, ordinary ψ v x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (L:ℝ) * ‖v‖)
    · filter_upwards with t
      exact (((hi.comp_add_right (t • v)).sub hi).const_mul t⁻¹).integrableOn.1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      apply ae_of_all
      intro x
      have hp : 0 < t := ht
      have h' := hl.norm_sub_le (x+t • v) x
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le] at h'
      rw [show F t x = _ by rfl,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
      exact (mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)
    · exact integrableOn_const (show volume (unitBall n) ≠ ⊤ from measure_ball_lt_top.ne)
    · apply ae_of_all
      intro x
      have ha := (hd.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
      have ha' := hasDerivAt_iff_tendsto_slope_zero.mp ha
      simpa only [F,ordinary,zero_add,zero_smul,add_zero,smul_eq_mul] using
        ha'.mono_left (nhdsGT_le_nhdsNE 0)
  apply ht.congr'
  filter_upwards with t
  exact (integral_const_mul _ _).trans (congrArg (fun r : ℝ => t⁻¹ * r)
    (integral_sub (hi.comp_add_right (t • v)).integrableOn hi.integrableOn))

/-- Uniform ordinary derivative estimate on the unit ball, by
translation into the enclosing ball of radius 1+t. -/
theorem ballBound (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hb : ∀ x, ‖ψ x‖ ≤ 1) (hv : ‖v‖ = 1) :
    ‖∫ x in unitBall n, ordinary ψ v x‖ ≤ 2 * ((n:ℝ) * volume.real (unitBall n)) := by
  have h : HasDerivAt (fun t : ℝ => (1+t)^n) (n:ℝ) 0 := by
    convert! (((hasDerivAt_id' (0:ℝ)).const_add (1:ℝ)).pow n) using 1
    simp
  have h' : Tendsto (fun t : ℝ => t⁻¹ * ((1+t)^n - 1)) (𝓝[>] 0) (𝓝 (n:ℝ)) := by
    simpa only [zero_add,add_zero,one_pow,smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left (nhdsGT_le_nhdsNE 0)
  apply le_of_tendsto_of_tendsto (ballDerivative hd hc v).norm
    ((h'.mul_const (volume.real (unitBall n))).const_mul 2)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_left (ballLoss (hd.continuous.integrable_of_hasCompactSupport hc)
    hb hv hp) (inv_nonneg.mpr hp.le)).trans_eq (by ring)

#print axioms ballBound

theorem ordinaryZero (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space n) :
    (∫ x, ordinary ψ v x) = 0 := by
  have h := ordinarySymbol hd hc v 0
  simpa [← phaseIntegral,phase,toC,integral_complex_ofReal] using h

theorem ordinaryOff {x : Space n} (hx : x ∉ tsupport ψ) (v : Space n) :
    ordinary ψ v x = 0 := by
  rw [ordinary,image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport (fderiv ℝ ψ) from fun h => hx (tsupport_fderiv_subset ℝ h))]
  rfl

/-- The distributional directional derivative of the indicator of the
unit ball has no integrable density.  First localise away from the
sphere, then test with a linear function cut off outside a larger ball. -/
theorem noDensity [NeZero n] (hv : ‖v‖ = 1) (a : ℝ) (ha : a ≠ 0)
    (g : Space n → ℝ) (hg : Integrable g)
    (he : ∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, ψ x * g x) = a * ∫ x in unitBall n, ordinary ψ v x) : False := by
  have h₁ : ∀ᵐ x, x ∈ unitBall n → g x = 0 := by
    apply (show IsOpen (unitBall n) from isOpen_ball).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.locallyIntegrable.locallyIntegrableOn _)
    intro ψ hd hc hs
    simp only [smul_eq_mul]
    rw [he ψ hd hc,← integral_indicator (show MeasurableSet (unitBall n) from measurableSet_ball)]
    have hh : (unitBall n).indicator (ordinary ψ v) = ordinary ψ v := by
      funext x
      by_cases hx : x ∈ unitBall n
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx,ordinaryOff (fun h => hx (hs h))]
    rw [hh,ordinaryZero hd hc, mul_zero]
  have h₂ : ∀ᵐ x, x ∈ (closedBall (0:Space n) 1)ᶜ → g x = 0 := by
    apply isClosed_closedBall.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.locallyIntegrable.locallyIntegrableOn _)
    intro ψ hd hc hs
    simp only [smul_eq_mul]
    rw [he ψ hd hc,show (∫ x in unitBall n, ordinary ψ v x) = 0 from ?_,mul_zero]
    rw [← integral_zero (μ:=volume.restrict (unitBall n)) (G:=ℝ)]
    apply setIntegral_congr_fun (show MeasurableSet (unitBall n) from measurableSet_ball)
    intro x hx
    exact ordinaryOff (fun h => hs h (ball_subset_closedBall hx)) _
  have hz : ∀ᵐ x, g x = 0 := by
    have h₃ : ∀ᵐ x, x ∉ sphere (0:Space n) 1 := by
      rw [ae_iff]
      simpa [Metric.sphere] using volume.addHaar_sphere (0:Space n) 1
    filter_upwards [h₁,h₂,h₃] with x h k m
    rcases lt_trichotomy (dist x 0) 1 with hx | hx | hx
    · exact h (mem_ball.mpr hx)
    · exact (m (mem_sphere.mpr hx)).elim
    exact k (fun he => hx.not_ge (mem_closedBall.mp he))
  let b : ContDiffBump (0:Space n) := ⟨1,2,one_pos,by norm_num⟩
  let l := innerSL ℝ v
  let u := fun x => b x * l x
  have hu : ContDiff ℝ ∞ u := b.contDiff.mul l.contDiff
  have hc : HasCompactSupport u := b.hasCompactSupport.mul_right
  have h : (∫ x, u x * g x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  have h' : (∫ x in unitBall n, ordinary u v x) = volume.real (unitBall n) := by
    rw [← setIntegral_one_eq_measureReal]
    apply setIntegral_congr_fun (show MeasurableSet (unitBall n) from measurableSet_ball)
    intro x hx
    have hu' : u =ᶠ[𝓝 x] ⇑l := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact congrArg (fun r : ℝ => r * l y)
        (b.one_of_mem_closedBall (ball_subset_closedBall hy)) |>.trans (one_mul _)
    rw [ordinary,hu'.fderiv_eq,l.fderiv]
    change ⟪v,v⟫ = 1
    rw [real_inner_self_eq_norm_sq,hv,one_pow]
  rw [he u hu hc,h'] at h
  have hp : 0 < volume.real (unitBall n) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  exact mul_ne_zero ha hp.ne' h

#print axioms noDensity

end Inversion

end NonLocalLib.Application.C10
