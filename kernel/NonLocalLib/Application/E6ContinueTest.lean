module

public import NonLocalLib.Application.E6ContinueFixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Uniform energy of compact C¹ spacetime tests

The projected spatial support is compact. A global Lipschitz bound on
the test controls the near-diagonal singularity. A uniform value bound
controls the tail. The same majorant works for every time slice.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Conservation E6TimePairing E12Energy Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c m : ℝ} {φ : ℝ × E → ℝ}

theorem uniform_lift (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hk : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ) :
    ∃ D : ℝ, ∀ t : ℝ, ∃ W : Energy (jumps μ σ c),
      Test (jumps μ σ c) (slice φ t) W ∧ ‖W‖^2 ≤ D := by
  let a := exponent E σ
  have hg : Integrable (gain 2 a) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ.1) (add_lt_add_right hσ.2 _)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hd.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hd (by norm_num)
  let M := max (2*B) (L:ℝ)
  have hM : 0 ≤ M := L.coe_nonneg.trans (le_max_right _ _)
  have h₀ (t : ℝ) (x y : E) : |φ (t,x)-φ (t,y)| ≤ M*min ‖x-y‖ 1 := by
    rw [← Real.norm_eq_abs]
    rcases le_total ‖x-y‖ 1 with h|h
    · rw [min_eq_left h]
      have he := hL.dist_le_mul (t,x) (t,y)
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm] at he
      exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [min_eq_right h,mul_one]
    apply (norm_sub_le _ _).trans
    apply le_trans _ (le_max_left _ _)
    linarith only [hB (t,x),hB (t,y)]
  let S := Prod.snd '' tsupport φ
  have hS : IsCompact S := IsCompact.image hk continuous_snd
  let χ := S.indicator (fun _ : E => (1:ℝ))
  have hχ : Integrable χ μ :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  have hχ' : Measurable χ := measurable_const.indicator hS.measurableSet
  have hg' := pair_int hχ' hχ hg
  let D := fun z : E × E => ENNReal.ofReal (c*radial a (z.1-z.2))
  have hD : Measurable D := by unfold D radial; fun_prop
  have hD' : ∀ᵐ z ∂μ.prod μ, D z < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let q := fun z : E × E => (M*min ‖z.1-z.2‖ 1)^2*(χ z.1+χ z.2)
  have hq : Integrable q (jumps μ σ c) := by
    change Integrable q ((μ.prod μ).withDensity D)
    apply (integrable_withDensity_iff_integrable_smul' hD hD').mpr
    apply (hg'.const_mul (c*M^2)).congr
    refine Eventually.of_forall fun z => ?_
    simp only [D,smul_eq_mul,ENNReal.toReal_ofReal (mul_nonneg hc.le (rad_nn _ _)),gain,q]
    rw [Real.rpow_two]
    ring
  refine ⟨∫ z, q z ∂jumps μ σ c,?_⟩
  intro t
  have hφ : Measurable (slice φ t) :=
    (hd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hi : Measurable (inc (slice φ t)) :=
    (hφ.comp measurable_fst).sub (hφ.comp measurable_snd)
  have hn (x : E) : 0 ≤ χ x := indicator_nonneg (fun _ _ => zero_le_one) _
  have hb (z : E × E) : (inc (slice φ t) z)^2 ≤ q z := by
    change (φ (t,z.1)-φ (t,z.2))^2 ≤ _
    unfold q
    by_cases hz : φ (t,z.1) = φ (t,z.2)
    · rw [hz,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (add_nonneg (hn _) (hn _))
    have h₁ : 1 ≤ χ z.1+χ z.2 := by
      have mem (x : E) (hx : φ (t,x) ≠ 0) : χ x = 1 :=
        indicator_of_mem (show x ∈ S from ⟨(t,x),subset_tsupport φ hx,rfl⟩) _
      by_cases h : φ (t,z.1) = 0
      · rw [mem z.2 (fun hy => hz (h.trans hy.symm))]
        exact le_add_of_nonneg_left (hn _)
      rw [mem z.1 h]
      exact le_add_of_nonneg_right (hn _)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (h₀ t z.1 z.2) 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) h₁)
  have hi' : Integrable (fun z => (inc (slice φ t) z)^2) (jumps μ σ c) :=
    hq.mono' (hi.pow_const _).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hb z)
  have hp := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr hi'
  refine ⟨hp.toLp _,⟨⟨hφ,hp.coeFn_toLp⟩,B,fun x => hB (t,x)⟩,?_⟩
  rw [← l2_sq]
  apply le_trans _ (integral_mono hi' hq hb)
  exact le_of_eq (integral_congr_ae (hp.coeFn_toLp.mono fun _ h => congrArg (·^2) h))

#print axioms uniform_lift

end NonLocalLib.Application.E6Continue
