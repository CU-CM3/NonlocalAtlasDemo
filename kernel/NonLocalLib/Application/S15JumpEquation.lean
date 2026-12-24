module

public import NonLocalLib.Application.S15JumpRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · The pointwise periodic equation

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

Passing to the integral limit gives a genuine solution at every
point of the sign profile. The analytic jump subtraction leaves a
continuous correction with the once-averaged forcing.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

lemma direct_odd (δ C : ℝ) (N : ℕ) (t : ℝ) : direct δ C N (-t) = -direct δ C N t := by
  simp only [direct,directMode,sourceMode,wave,mul_neg,sin_neg,neg_div,
    Finset.sum_neg_distrib]

lemma direct_periodic (δ C : ℝ) (N : ℕ) : Function.Periodic (direct δ C N) (2*π) := by
  intro t
  simp only [direct,directMode,sourceMode,fun j => wave_periodic j t]

lemma solution_periodic (hδ : 0 < δ) (hC : 0 < C) :
    Function.Periodic (solution δ C) (2*π) := by
  intro t
  have hs := direct_limit hδ hC (t+2*π)
  simp only [fun N => direct_periodic δ C N t] at hs
  exact tendsto_nhds_unique hs (direct_limit hδ hC t)

lemma solution_odd (hδ : 0 < δ) (hC : 0 < C) (t : ℝ) :
    solution δ C (-t) = -solution δ C t := by
  have hs := direct_limit hδ hC (-t)
  simp only [direct_odd] at hs
  exact tendsto_nhds_unique hs (direct_limit hδ hC t).neg

lemma forcing_measurable : Measurable forcing := by
  exact Measurable.ite (measurableSet_lt measurable_const continuous_sin.measurable)
    measurable_const (Measurable.ite
      (measurableSet_lt continuous_sin.measurable measurable_const) measurable_const measurable_const)

lemma forcing_integrable (a b t : ℝ) :
    IntegrableOn (fun z => forcing (t+z)) (Icc a b) volume := by
  have he : IntegrableOn (fun _ => (1:ℝ)) (Icc a b) volume := integrableOn_const
  exact he.mono' (forcing_measurable.comp
    (measurable_const.add measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ => forcing_bound _)

lemma regular_integrable (hδ : 0 < δ) (hC : 0 < C) (a b t : ℝ) :
    IntegrableOn (fun z => correction δ C (t+z)) (Icc a b) volume :=
  ((continuous_correction hδ hC).comp
    (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc

lemma solution_integrable (hδ : 0 < δ) (hC : 0 < C) (a b t : ℝ) :
    IntegrableOn (fun z => solution δ C (t+z)) (Icc a b) volume :=
  ((forcing_integrable a b t).div_const _).add (regular_integrable hδ hC a b t)

lemma mean_zero (hδ : 0 < δ) (hC : 0 < C) :
    (∫ t in Icc (-π) π, solution δ C t) = 0 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
  have hs := intervalIntegral.integral_comp_neg (a := -π) (b := π) (solution δ C)
  simp only [solution_odd hδ hC,intervalIntegral.integral_neg,neg_neg] at hs
  linarith

lemma average_limit (hδ : 0 < δ) (hC : 0 < C) (t : ℝ) :
    Tendsto (fun N => average δ (direct δ C N) t) atTop (𝓝 (average δ (solution δ C) t)) := by
  unfold average
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence
    (fun _ => 5 / C + ∑' j, |amplitude δ C j|) ?_ ?_ ?_ ?_
  · exact fun n => ((direct_continuous δ C n).comp
      (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact integrableOn_const
  · exact fun n => Eventually.of_forall fun _ => direct_bound hδ hC n _
  · exact Eventually.of_forall fun _ => direct_limit hδ hC _

lemma exact_equation (hδ : 0 < δ) (hC : 0 < C) (t : ℝ) :
    diffusion δ C (solution δ C) t = forcing t := by
  have hl := ((direct_limit hδ hC t).sub (average_limit hδ hC t)).const_mul C
  have he : Tendsto (fun N => diffusion δ C (direct δ C N) t) atTop
      (𝓝 (diffusion δ C (solution δ C) t)) := hl
  simp only [direct_equation hδ hC] at he
  exact tendsto_nhds_unique he (source_limit t)

lemma correction_equation (hδ : 0 < δ) (hC : 0 < C) (t : ℝ) :
    diffusion δ C (correction δ C) t = average δ forcing t := by
  have he := exact_equation hδ hC t
  have ha : average δ (solution δ C) t =
      average δ forcing t / C + average δ (correction δ C) t := by
    unfold average solution
    rw [integral_add ((forcing_integrable _ _ _).div_const _)
      (regular_integrable hδ hC _ _ _),integral_div]
    ring
  rw [diffusion,ha,solution] at he
  rw [diffusion]
  field_simp at he ⊢
  linarith

lemma continuous_average (hδ : 0 < δ) {u : ℝ → ℝ}
    (hi : ∀ a b, IntervalIntegrable u volume a b) : Continuous (average δ u) := by
  have hL := intervalIntegral.continuous_primitive hi 0
  have hd : ∀ t, average δ u t =
      ((∫ z in (0:ℝ)..(t+δ), u z) - (∫ z in (0:ℝ)..(t+(-δ)), u z)) / (2*δ) := by
    intro t
    rw [average,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
      (neg_le_self hδ.le),intervalIntegral.integral_comp_add_left,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (t + -δ))
        (hi (t + -δ) (t+δ)), add_sub_cancel_left]
  rw [funext hd]
  exact ((hL.comp (continuous_id.add continuous_const)).sub
    (hL.comp (continuous_id.add continuous_const))).div_const _

lemma average_continuous (hδ : 0 < δ) : Continuous (average δ forcing) := by
  have he : average δ forcing = diffusion δ 1 (correction δ 1) :=
    funext fun t => (correction_equation hδ one_pos t).symm
  rw [he]
  have hc := continuous_correction hδ one_pos
  exact continuous_const.mul (hc.sub (continuous_average hδ hc.intervalIntegrable))

#print axioms exact_equation
#print axioms correction_equation
#print axioms mean_zero

lemma regularSum_equation (hδ : 0 < δ) (hC : 0 < C) (N : ℕ) (t : ℝ) :
    diffusion δ C (regularSum δ C N) t = average δ (source N) t := by
  have he := direct_equation hδ hC N t
  have ha : average δ (direct δ C N) t =
      average δ (source N) t / C + average δ (regularSum δ C N) t := by
    unfold average
    simp only [direct_split hδ hC]
    have h₁ : IntegrableOn (fun z => source N (t+z)) (Icc (-δ) δ) volume :=
      ((source_continuous N).comp
        (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
    have hc : Continuous (regularSum δ C N) :=
      continuous_finsetSum _ fun j _ => regularMode_continuous δ C j
    have h₂ : IntegrableOn (fun z => regularSum δ C N (t+z)) (Icc (-δ) δ) volume :=
      (hc.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_add (h₁.div_const _) h₂, integral_div]
    ring
  rw [diffusion,ha,direct_split hδ hC] at he
  rw [diffusion]
  field_simp at he ⊢
  linarith

#print axioms regularSum_equation

end NonLocalLib.Application.S15.FourierJump
