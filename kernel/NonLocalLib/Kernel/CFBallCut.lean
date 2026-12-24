module

public import NonLocalLib.Kernel.Fractional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional interactions across spheres

Estimate the exterior interaction of a ball with its complement by
rescaling at the distance of the interior point from the boundary.
The open range 0 < s < 1 is exactly what the shell integral uses.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set Metric Module NonLocalLib.Kernel.Fractional
open scoped ENNReal

namespace NonLocalLib.Kernel.BallCut

variable {ε s R : ℝ}

/-- Dilation of a nonnegative integral, with no finiteness requirement. -/
theorem massDilation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → ℝ≥0∞) (hε : 0 < ε) :
    (∫⁻ x, f x ∂μ) = ENNReal.ofReal (ε^finrank ℝ V) * ∫⁻ x, f (ε • x) ∂μ := by
  have he : MeasurableEmbedding (fun x : V => ε • x) :=
    (Homeomorph.smulOfNeZero ε hε.ne').measurableEmbedding
  have hp : 0 < ε^finrank ℝ V := by positivity
  rw [← he.lintegral_map,Measure.map_addHaar_smul μ hε.ne',lintegral_smul_measure,
    smul_eq_mul,abs_of_pos (inv_pos.mpr hp), ENNReal.ofReal_inv_of_pos hp,
    ← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top,one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The outer integral is supported away from the singularity at scale
d = R - dist x c. Estimate by an integrable whole-space envelope. -/
theorem exteriorSlice (s : ℝ) (c : E) {x : E} (hx : x ∈ ball c R) :
    (∫⁻ y in (ball c R)ᶜ, ENNReal.ofReal (weight s (y-x))) ≤
    ENNReal.ofReal ((R - dist x c)^(-s)) *
      ∫⁻ z : E, ENNReal.ofReal (majorant (finrank ℝ E) 1 s 1 (1/2) ‖z‖) := by
  let d := R - dist x c
  let n := finrank ℝ E
  have hd : 0 < d := sub_pos.mpr (mem_ball.mp hx)
  let g := fun z : E => ENNReal.ofReal (majorant n 1 s 1 (1/2) ‖z‖)
  have he : d^(-s) = d^n * d^(-(n:ℝ)-s) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hd]
    congr 1
    ring
  change _ ≤ ENNReal.ofReal (d^(-s)) * ∫⁻ z, g z
  rw [← lintegral_indicator measurableSet_ball.compl,← lintegral_add_left_eq_self _ x,
    massDilation volume _ hd,he,ENNReal.ofReal_mul (by positivity),mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal (d^(-(n:ℝ)-s))) g ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  apply lintegral_mono
  intro z
  dsimp only
  by_cases h : x+d • z ∈ (ball c R)ᶜ
  · have ht : R ≤ dist (x+d • z) c := le_of_not_gt (fun h' => h (mem_ball.mpr h'))
    have hdist := dist_triangle (x+d • z) x c
    rw [dist_eq_norm _ x,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le] at hdist
    have hz : 1 ≤ ‖z‖ := (mul_le_mul_iff_right₀ hd).mp (by unfold d at *; linarith)
    have hz' : (if ‖z‖ ≤ 1 then 1 * ‖z‖ else 2 * (1/2:ℝ)) = 1 := by
      split <;> linarith
    rw [indicator_of_mem h,add_sub_cancel_left,weight,norm_smul,Real.norm_of_nonneg hd.le,
      Real.mul_rpow hd.le (norm_nonneg _),ENNReal.ofReal_mul (by positivity)]
    unfold g majorant
    rw [hz',one_mul,one_mul]
  · rw [indicator_of_notMem h]
    exact bot_le

variable [Nontrivial E]

theorem integrableShell (hs : s < 1) :
    IntegrableOn (fun z : E => (1 - ‖z‖)^(-s)) (ball 0 1) := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun t => (1-t)^(-s))]
  have hi : IntegrableOn (fun t : ℝ => (1-t)^(-s)) (Ioc 0 1) := by
    have hh := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1)
      (by linarith : -1 < -s)).comp_sub_left 1
    simpa only [sub_zero,sub_self] using hh.symm.1
  apply (hi.mono_set Ioo_subset_Ioc_self).integrable.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h0 := ht.1
  have h1 := sub_pos.mpr ht.2
  rw [smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ h0.le ht.2.le)

omit [Nontrivial E] in
theorem shellScaling (s : ℝ) (c : E) (hR : 0 < R) :
    (∫⁻ x in ball c R, ENNReal.ofReal ((R - dist x c)^(-s))) =
    ENNReal.ofReal (R^((finrank ℝ E:ℝ)-s)) *
      ∫⁻ z in ball (0:E) 1, ENNReal.ofReal ((1-‖z‖)^(-s)) := by
  rw [← lintegral_indicator measurableSet_ball,← lintegral_indicator measurableSet_ball,
    ← lintegral_add_left_eq_self _ c, massDilation volume _ hR,
    sub_eq_add_neg (finrank ℝ E:ℝ), Real.rpow_add hR,Real.rpow_natCast,
    ENNReal.ofReal_mul (by positivity),mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal (R^(-s))) _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr
  intro z
  have hd : dist (c + R • z) c = R * ‖z‖ := by
    rw [dist_eq_norm, add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
  have hm : c + R • z ∈ ball c R ↔ z ∈ ball (0:E) 1 := by
    rw [mem_ball,mem_ball,hd,dist_zero_right,mul_lt_iff_lt_one_right hR]
  by_cases hz : z ∈ ball (0:E) 1
  · have ht : 0 ≤ 1-‖z‖ := by
      rw [mem_ball,dist_zero_right] at hz
      linarith
    rw [indicator_of_mem (hm.mpr hz),indicator_of_mem hz,hd,
      show R-R*‖z‖ = R*(1-‖z‖) by ring,Real.mul_rpow hR.le ht,
      ENNReal.ofReal_mul (by positivity)]
  · rw [indicator_of_notMem (mt hm.mp hz),indicator_of_notMem hz,mul_zero]

/-- Uniform fractional perimeter bound for balls in any finite dimension. -/
theorem ballInteraction (hs : 0 < s) (hs' : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : E, ∀ R : ℝ, 0 < R →
      (∫⁻ x in ball c R, ∫⁻ y in (ball c R)ᶜ, ENNReal.ofReal (weight s (y-x))) ≤
        ENNReal.ofReal (C * R^((finrank ℝ E:ℝ)-s)) := by
  let S := ∫⁻ z in ball (0:E) 1, ENNReal.ofReal ((1-‖z‖)^(-s))
  let T := ∫⁻ z : E, ENNReal.ofReal (majorant (finrank ℝ E) 1 s 1 (1/2) ‖z‖)
  have hf : S < ∞ := (integrableShell hs').integrable.lintegral_lt_top
  have ht : T < ∞ := (majorant_integrable hs hs' 1 1 (1/2)).lintegral_lt_top
  refine ⟨(S*T).toReal,ENNReal.toReal_nonneg,?_⟩
  intro c R hR
  apply le_trans (setLIntegral_mono' measurableSet_ball
    (fun _ hx => exteriorSlice s c hx))
  rw [lintegral_mul_const' _ _ ht.ne,shellScaling s c hR,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top hf.ne ht.ne),mul_assoc,mul_comm]

#print axioms ballInteraction

end NonLocalLib.Kernel.BallCut
