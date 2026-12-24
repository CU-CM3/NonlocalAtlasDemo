module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10StrictJumps
public import Mathlib.Analysis.Calculus.ParametricIntegral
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

open Derivative NonLocalLib.Kernel.Increment

variable {f ψ : Space n → ℝ} {D : VectorMeasure (Space n) (Space n)}
  {σ : Space n → Space n}

/-- Classical BV in polar coordinates. The last identity is precisely
the distributional derivative tested against scalar test functions
times constant vectors. All directions, hence all components, are tested. -/
def ClassicalPolar (f : Space n → ℝ) (D : VectorMeasure (Space n) (Space n))
    (σ : Space n → Space n) : Prop :=
  IsFiniteMeasure D.variation ∧ Integrable σ D.variation ∧
  (∀ᵐ x ∂D.variation, ‖σ x‖ = 1) ∧ D = D.variation.withDensityᵥ σ ∧
  ∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ v,
    (∫ x, f x * ordinary ψ v x) = -(∫ x, ψ x * ⟪v,σ x⟫ ∂D.variation)

theorem ordinaryShift (hd : ContDiff ℝ ∞ ψ) (v z x : Space n) :
    ordinary (fun y => ψ (y+z)) v x = ordinary ψ v (x+z) := by
  have h := ((hd.differentiable (by simp) (x+z)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).add_const z)).fderiv
  change fderiv ℝ (ψ ∘ (fun y => id y + z)) x v = _
  rw [h]
  rfl

theorem classicalBound (hD : ClassicalPolar f D σ) (hd : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hb : ∀ x, ‖ψ x‖ ≤ 1) (v z : Space n) :
    ‖∫ x, f x * ordinary ψ v (x+z)‖ ≤ ‖v‖ * D.variation.real univ := by
  let _ := hD.1
  have hd' : ContDiff ℝ ∞ (fun x => ψ (x+z)) := hd.comp (contDiff_id.add contDiff_const)
  have hc' : HasCompactSupport (fun x => ψ (x+z)) := hc.comp_homeomorph (Homeomorph.addRight z)
  simp_rw [← ordinaryShift hd v z]
  rw [hD.2.2.2.2 _ hd' hc',norm_neg,mul_comm,← smul_eq_mul,← integral_const]
  apply (norm_integral_le_integral_norm _).trans
  have h : ∀ᵐ x ∂D.variation, ‖ψ (x+z) * ⟪v,σ x⟫‖ ≤ ‖v‖ := by
    filter_upwards [hD.2.2.1] with x hx
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans
      ((norm_inner_le_norm _ _).trans ?_)
    rw [hx,mul_one]
  exact integral_mono_ae ((integrable_const (μ:=D.variation) ‖v‖).mono'
    (hd'.continuous.aestronglyMeasurable.mul (hD.2.1.const_inner (𝕜:=ℝ) v).1) h).norm
    (integrable_const _) h

theorem testDerivative (hf : Integrable f) (hd : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (v : Space n) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ x, f x * ψ (x + r • v))
      (∫ x, f x * ordinary ψ v (x + t • v)) t := by
  let F := fun (r : ℝ) x => f x * ψ (x+r • v)
  let H := fun (r : ℝ) x => f x * ordinary ψ v (x+r • v)
  obtain ⟨hd',hc'⟩ := ordinarySmooth hd hc v
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨M,hM⟩ := hc'.exists_bound_of_continuous hd'.continuous
  have hfm (r) : AEStronglyMeasurable (F r) volume := hf.1.mul
    (hd.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hfi : Integrable (F t) := by
    refine (hf.norm.mul_const B).mono' (hfm t) ?_
    filter_upwards with x
    rw [show F t x = _ from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hHm : AEStronglyMeasurable (H t) volume := hf.1.mul
    (hd'.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hb : ∀ᵐ x, ∀ r ∈ (univ : Set ℝ), ‖H r x‖ ≤ ‖f x‖ * M := by
    filter_upwards with x
    intro r _
    rw [show H r x = _ from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hdiff : ∀ᵐ x, ∀ r ∈ (univ : Set ℝ), HasDerivAt (fun u => F u x) (H r x) r := by
    filter_upwards with x
    intro r _
    have hl : HasDerivAt (fun u : ℝ => x + u • v) v r := by
      simpa using ((hasDerivAt_id' r).smul_const v).const_add x
    exact (((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hl).const_mul (f x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=H) univ_mem
    (Eventually.of_forall hfm) hfi hHm hb (hf.norm.mul_const M) hdiff).2

/-- Recover the L¹ norm without assuming a measurable sign function
has smooth compact support. Smooth approximants of f are regularized
by a positive square-root denominator. -/
theorem scalarDual (hf : Integrable f) {A : ℝ}
    (h : ∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, ‖ψ x‖ ≤ 1) → (∫ x, f x * ψ x) ≤ A) : (∫ x, ‖f x‖) ≤ A := by
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  have hp (k) : 0 < δ k := by unfold δ; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w hc hd he using fun k : ℕ =>
    MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
      (memLp_one_iff_integrable.mpr hf) (hp k)
  have ht : Tendsto (fun k => eLpNorm (w k - f) 1 volume) atTop (𝓝 0) := by
    have h' := ENNReal.tendsto_ofReal hδ
    rw [ENNReal.ofReal_zero] at h'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => bot_le) (fun k => (eLpNorm_sub_comm _ _ 1 volume).trans_le (he k))
  obtain ⟨φ,_,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (f:=w) (g:=f) one_ne_zero ht).exists_seq_tendsto_ae
  let u := fun k x => w (φ k) x / Real.sqrt (δ k + w (φ k) x ^ 2)
  have hu (k) : ContDiff ℝ ∞ (u k) := by
    have h' (x) : 0 < δ k + w (φ k) x ^ 2 := add_pos_of_pos_of_nonneg (hp k) (sq_nonneg _)
    exact (hd _).div ((contDiff_const.add ((hd _).pow 2)).sqrt (fun x => (h' x).ne'))
      (fun x => (Real.sqrt_pos.mpr (h' x)).ne')
  have hc' (k) : HasCompactSupport (u k) :=
    (hc _).comp_left (g:=fun y : ℝ => y / Real.sqrt (δ k + y ^ 2)) (by simp)
  have hb (k x) : ‖u k x‖ ≤ 1 := by
    have h' := hp k
    rw [show u k x = _ by rfl,norm_div,Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),div_le_one (by positivity),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left h'.le)
  have h₁ : Tendsto (fun k => ∫ x, f x * u k x) atTop (𝓝 (∫ x, ‖f x‖)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun k => hf.1.mul (hu k).continuous.aestronglyMeasurable) hf.norm
    · intro k
      filter_upwards with x
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb k _)
    filter_upwards [ha] with x hx
    by_cases h0 : f x = 0
    · simp [h0]
    have hh := (hδ.add (hx.pow 2)).sqrt
    rw [zero_add,Real.sqrt_sq_eq_abs] at hh
    have ht' := (hx.div hh (abs_ne_zero.mpr h0)).const_mul (f x)
    rw [← mul_div_assoc,← sq,← sq_abs, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr h0)] at ht'
    exact ht'
  exact le_of_tendsto h₁ (Eventually.of_forall fun i => h _ (hu i) (hc' i) (hb i))

#print axioms scalarDual

/-- Ordinary BV translations controlled directly by the distributional
derivative, without invoking a smooth BV density theorem. -/
theorem classicalTranslation (hf : Integrable f) (hD : ClassicalPolar f D σ)
    (v : Space n) : (∫ x, ‖diff f v x‖) ≤ ‖v‖ * D.variation.real univ := by
  apply scalarDual (integrable_diff hf v)
  intro ψ hd hc hb
  let F := fun r : ℝ => ∫ x, f x * ψ (x+r • v)
  have hd' (r) := testDerivative hf hd hc v r
  have hm : ∀ r ∈ univ, DifferentiableAt ℝ F r := fun r _ => (hd' r).differentiableAt
  have hb' : ∀ r ∈ univ, ‖deriv F r‖ ≤ ‖v‖ * D.variation.real univ := by
    intro r _
    rw [show deriv F r = _ from (hd' r).deriv]
    exact classicalBound hD hd hc hb _ _
  have hh := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_deriv_le hm hb'
    (mem_univ 0) (mem_univ (-1))
  have hi (g : Space n → ℝ) (hg : Integrable g) : Integrable (fun x => g x * ψ x) := by
    refine hg.mono (hg.1.mul hd.continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
  have he : (∫ x, f (x+v) * ψ x) = F (-1) := by
    rw [← integral_sub_right_eq_self (fun x => f (x+v) * ψ x) v]
    simp [F,sub_eq_add_neg]
  simp only [diff,sub_mul]
  rw [integral_sub (hi _ (hf.comp_add_right v)) (hi _ hf),he,
    show (∫ x, f x * ψ x) = F 0 by simp [F]]
  refine (le_abs_self _).trans ?_
  simpa only [sub_zero,norm_neg,norm_one,mul_one,Real.norm_eq_abs] using hh

#print axioms classicalTranslation

def classicalCost (n : ℕ) (s : ℝ) :=
  ∫ z : Space n, majorant (Module.finrank ℝ (Space n)) 1 s 1 1 ‖z‖

theorem classicalJumps [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hD : ClassicalPolar f D σ) :
    Integrable (jump s f) (volume.prod volume) ∧
    seminorm s f ≤ classicalCost n s * BVnorm f D := by
  let Ψ := fun z : Space n => majorant (Module.finrank ℝ (Space n)) 1 s 1 1 ‖z‖
  have hi : Integrable Ψ := majorant_integrable hs hs' 1 1 1
  have hw (z : Space n) : 0 ≤ weight s z := Real.rpow_nonneg (norm_nonneg _) _
  have hj (x z : Space n) : 0 ≤ jump s f (x,z) := mul_nonneg (abs_nonneg _) (hw z)
  have hx (z : Space n) : Integrable (fun x => jump s f (x,z)) := by
    simpa only [jump,diff,Real.norm_eq_abs] using ((integrable_diff hf z).norm.mul_const (weight s z))
  have hJ : AEStronglyMeasurable (jump s f) (volume.prod volume) := by
    have h₁ : AEStronglyMeasurable (fun p : Space n × Space n => f p.1)
        (volume.prod volume) := hf.1.comp_fst
    have h₂ := h₁.comp_quasiMeasurePreserving
      (measurePreserving_add_prod volume volume).quasiMeasurePreserving
    have hw' : Measurable (fun p : Space n × Space n => weight s p.2) :=
      (measurable_norm.comp measurable_snd).pow measurable_const
    unfold jump
    simp_rw [← Real.norm_eq_abs]
    exact (h₂.sub h₁).norm.mul hw'.aestronglyMeasurable
  have bd (z : Space n) : (∫ x, jump s f (x,z)) ≤ Ψ z * BVnorm f D := by
    rw [show (∫ x, jump s f (x,z)) = (∫ x, ‖diff f z x‖) * weight s z by
      simp only [diff,jump,Real.norm_eq_abs,integral_mul_const]]
    have he' : Ψ z = (if ‖z‖ ≤ 1 then ‖z‖ else 2) * weight s z := by
      simp [Ψ,majorant,weight]
    rw [he',mul_right_comm _ (weight s z)]
    apply mul_le_mul_of_nonneg_right _ (hw z)
    split
    · exact (classicalTranslation hf hD z).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)) (by positivity))
    · exact (diff_bound hf z).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right ENNReal.toReal_nonneg) (by norm_num))
  have hp : Integrable (jump s f) (volume.prod volume) := by
    apply (integrable_prod_iff' hJ).mpr
    refine ⟨ae_of_all _ hx,?_⟩
    apply (hi.mul_const (BVnorm f D)).mono' hJ.norm.prod_swap.integral_prod_right'
    filter_upwards with z
    change ‖∫ x, ‖jump s f (x,z)‖‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Real.norm_of_nonneg (hj _ _)]
    exact bd z
  refine ⟨hp,?_⟩
  rw [seminorm,integral_prod_symm _ hp,classicalCost,← integral_mul_const]
  exact integral_mono hp.integral_prod_right (hi.mul_const _) bd


#print axioms classicalJumps

end Inversion

end NonLocalLib.Application.C10
