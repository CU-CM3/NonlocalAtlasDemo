module

public import NonLocalLib.Application.C9PotentialDerivative
public import NonLocalLib.Application.C10PotentialDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal Convolution

namespace NonLocalLib.Application.C9

variable {n : ℕ} {s : ℝ} {u : Space n → ℝ}

local notation "R" => Space n

open NonLocalLib.Kernel
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Increment
open scoped FourierTransform Real SchwartzMap

theorem schwartzJumps [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℝ)) :
    Integrable (jump s f) (volume.prod volume) := by
  have H : Integrable (⇑(SchwartzMap.fderivCLM ℝ R ℝ f)) := SchwartzMap.integrable _
  have I : Integrable (fun x => ‖fderiv ℝ f x‖) := by
    simpa only [SchwartzMap.fderivCLM_apply] using H.norm
  have hf : Integrable (⇑f) := SchwartzMap.integrable _
  have c : ContDiff ℝ ∞ (⇑f) := f.smooth ⊤
  have m : Measurable (jump s f) := by
    have hw : Measurable (fun p : R × R => weight s p.2) :=
      (measurable_norm.comp measurable_snd).pow measurable_const
    unfold jump
    simp_rw [← Real.norm_eq_abs]
    exact (((c.continuous.measurable.comp (measurable_fst.add measurable_snd)).sub
      (c.continuous.measurable.comp measurable_fst)).norm).mul hw
  have i (z : R) : Integrable (fun x => jump s f (x,z)) := by
    simpa only [jump,diff,Real.norm_eq_abs] using
      ((integrable_diff hf z).norm.mul_const (weight s z))
  apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ i,?_⟩
  have a1 : Integrable (fun z : R => majorant (Module.finrank ℝ R) 1 s
      (∫ x, ‖fderiv ℝ f x‖) (∫ x, ‖f x‖) ‖z‖) := majorant_integrable hs lt _ _ _
  apply a1.mono' m.aestronglyMeasurable.norm.prod_swap.integral_prod_right'
  filter_upwards with z
  have w : 0 ≤ weight s z := Real.rpow_nonneg (norm_nonneg _) _
  have p (x) : 0 ≤ jump s f (x,z) := mul_nonneg (abs_nonneg _) w
  change ‖∫ x, ‖jump s f (x,z)‖‖ ≤ _
  simp only [Real.norm_of_nonneg (p _),Real.norm_of_nonneg (integral_nonneg p)]
  rw [show (∫ x, jump s f (x,z)) = (∫ x, ‖diff f z x‖) * weight s z by
    simp only [diff,jump,Real.norm_eq_abs,integral_mul_const],majorant,one_mul]
  apply mul_le_mul_of_nonneg_right _ w
  split
  · exact first_order hf (fun x => (c.differentiable (by simp) x).hasFDerivAt)
      (c.continuous_fderiv (by simp)) I z
  exact diff_bound hf z

theorem schwartzIncrement [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℝ)) :
    Integrable (Function.uncurry (increment s f)) (volume.prod volume) :=
  slope_integrable (C10.normalization_pos n hs lt).le hs f.continuous.stronglyMeasurable
    (schwartzJumps hs lt f)

theorem factor_eq [NeZero n] (hs : 0 < s) :
    gammaRiesz n (1-s) = factor n s := by
  have p := denomPos (n:=n) hs
  have q : ((n:ℝ) + s - 1)/2 ≠ 0 := by positivity
  rw [gammaRiesz,factor,C10.normalization,
    show (n:ℝ) - (1-s) = (n:ℝ)+s-1 by ring,
    show ((n:ℝ) + s + 1)/2 = ((n:ℝ)+s-1)/2 + 1 by ring,
    Real.Gamma_add_one q,show -(n:ℝ)/2 = -((n:ℝ)/2) by ring,
    Real.rpow_neg Real.pi_pos.le,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
  have h : 0 < (2:ℝ)^s := by positivity
  generalize Real.Gamma ((1-s)/2) = D
  by_cases d : D = 0
  · simp [d]
  field_simp

theorem potential_eq [NeZero n] (hs : 0 < s) (u : R → ℝ) (y : R) :
    potential s u y = factor n s * measurePotential s volume u y := by
  rw [potential,convolution,← integral_sub_left_eq_self _ volume y,
    measurePotential,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ContinuousLinearMap.mul_apply',sub_sub_cancel,riesz,factor_eq hs,
    C10.Inversion.riesz,smul_eq_mul,show -((n:ℝ)-1+s) = 1-(n:ℝ)-s by ring,mul_assoc]

/-- The physical Riesz potential derivative acting on compact
tests agrees with the directed kernel from the real-space library. -/
theorem action_gradient [NeZero n] (hs : 0 < s) (lt : s < 1) (f : 𝓢(R,ℝ)) (e : R)
    {v : R → ℝ} (hv : ContDiff ℝ ∞ v) (sv : HasCompactSupport v) :
    Integrable (fun x => potential s f x * fderiv ℝ v x e) ∧
    Integrable (fun x => ⟪e,C10.grad s f x⟫ * v x) ∧
    fractionalAction s f e v = ∫ x, ⟪e,C10.grad s f x⟫ * v x := by
  have hf : Integrable (⇑f) := SchwartzMap.integrable _
  obtain ⟨dv,cs⟩ := ordinarySmooth hv sv e
  obtain ⟨B,b⟩ := cs.exists_bound_of_continuous dv.continuous
  have hdv := dv.continuous.integrable_of_hasCompactSupport (μ:=volume) cs
  obtain ⟨i,a⟩ := potentialTests hs lt hf dv.continuous.measurable hdv b
  have eq (x : R) : potential s f x * fderiv ℝ v x e =
      factor n s * (ordinary v e x • measurePotential s volume (⇑f) x) := by
    rw [potential_eq hs,smul_eq_mul,ordinary]
    ring
  have ig : Integrable (C10.grad s (⇑f)) := integrable_gradient (schwartzIncrement hs lt f)
  obtain ⟨M,m⟩ := sv.exists_bound_of_continuous hv.continuous
  have j : Integrable (fun x => ⟪e,C10.grad s f x⟫ * v x) := by
    simp_rw [mul_comm _ (v _)]
    exact (ig.const_inner (𝕜:=ℝ) e).bdd_mul hv.continuous.aestronglyMeasurable
      (ae_of_all _ m)
  refine ⟨(i.const_mul _).congr (Eventually.of_forall fun x => (eq x).symm),j,?_⟩
  have test : ContDiff ℝ ∞ (fun y => v y • e) := hv.smul contDiff_const
  have supp : HasCompactSupport (fun y => v y • e) := sv.smul_right
  obtain ⟨T,t⟩ := supp.exists_bound_of_continuous test.continuous
  obtain ⟨L,l⟩ := ContDiff.lipschitzWith_of_hasCompactSupport supp test (by simp)
  have parts := Fractional.parts (C10.normalization_pos n hs lt).le hs lt
    f.continuous.stronglyMeasurable hf (schwartzJumps hs lt f) l t
  have d (x) : divergence volume (kernel (C10.normalization n s) s) (fun y => v y • e) x =
      ⟪e,C10.grad s v x⟫ := by
    change _ = ⟪e,∫ z, increment s v x z⟫
    rw [← integral_inner ((smoothGradient hs lt hv sv).2.1 x)]
    simp only [divergence,trace,← sub_smul,real_inner_smul_left,increment,
      NonLocalLib.Kernel.Translation.slope,real_inner_smul_right]
  have pe (x) : ⟪v x • e,gradient volume (kernel (C10.normalization n s) s) (⇑f) x⟫ =
      ⟪e,C10.grad s f x⟫ * v x := by rw [real_inner_smul_left,mul_comm]; rfl
  simp only [d,pe] at parts
  rw [fractionalAction,← neg_inj,neg_neg,← parts]
  simp_rw [eq]
  rw [integral_const_mul,a,← integral_integral_swap
    (mixedInt hs lt hf dv.continuous.measurable hdv b),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [potentialSmooth hs lt hv sv]
  simp only [mixed,smul_eq_mul,integral_mul_const]
  ring

end NonLocalLib.Application.C9
