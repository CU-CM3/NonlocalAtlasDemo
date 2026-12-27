module

public import NonLocalLib.Application.E6CylinderTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passage from smooth tests to the positive part
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

open NonLocalLib.Kernel SignTest
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {h B c : ℝ} {U V : chamber μ Ω hσ}
  {f g r s : E → ℝ}

theorem defect_control {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U A D : H) {C : ℝ} (hh : 0 < h) (hg : 0 ≤ ⟪A,D⟫) (hb : ‖D‖ ≤ C * ‖A‖) :
    -⟪h • U,D⟫ ≤ h * (‖U-A‖ * (C * ‖A‖)) := by
  rw [real_inner_smul_left,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hh.le
  have he := (neg_le_abs ⟪U-A,D⟫).trans (abs_real_inner_le_norm (U-A) D)
  rw [inner_sub_left] at he
  exact le_trans (by linarith only [hg,he] : -⟪U,D⟫ ≤ ‖U-A‖ * ‖D‖)
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem Balance.approx (hu : Balance h U r) (hh : 0 < h)
    (a : tests Ω) (hc : 0 ≤ c) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, deriv (cutoff c n) x ∈ Icc 0 C) :
    (∫ x, r x * cutoff c n (foot a.val x) ∂ν₀) ≤
      h * (‖U-embed μ Ω hσ a‖ * (C * ‖embed μ Ω hσ a‖)) := by
  let A := embed μ Ω hσ a
  let D := embed μ Ω hσ (clipped a hc n)
  obtain ⟨hp,hb⟩ := test_pair (μ := μ) (hσ := hσ) a hc n hC hd
  refine le_trans (hu.eqn (clipped a hc n)).le ?_
  change -⟪h • U,D⟫ ≤ h * (‖U-A‖ * (C * ‖A‖))
  exact defect_control U A D hh hp hb

variable [Nontrivial E]

theorem recovery (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (U : chamber μ Ω hσ) :
    ∃ a : ℕ → tests Ω, Tendsto (fun k => embed μ Ω hσ (a k)) atTop (𝓝 U) ∧
      ∀ᵐ x ∂ν₀, Tendsto (fun k => foot (a k).val x) atTop (𝓝 (tr μ hb hσ U x)) := by
  obtain ⟨b,hb',ht⟩ := mem_closure_iff_seq_limit.mp ((dense μ Ω hσ) U)
  choose a ha using hb'
  have h₁ : Tendsto (fun k => embed μ Ω hσ (a k)) atTop (𝓝 U) :=
    ht.congr' (Eventually.of_forall fun k => (ha k).symm)
  obtain ⟨s,hs,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((tr μ hb hσ).continuous.tendsto _).comp h₁)).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂ν₀, ∀ k, tr μ hb hσ (embed μ Ω hσ (a k)) x = foot (a k).val x :=
    ae_all_iff.mpr fun k => tr_test_ae ho hb hσ (a k)
  refine ⟨a ∘ s,h₁.comp hs.tendsto_atTop,?_⟩
  filter_upwards [h₂,he] with x hx hy
  exact hx.congr' (Eventually.of_forall fun k => hy (s k))

theorem Balance.sign (hu : Balance h U r) (hh : 0 < h)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : 0 ≤ c) (n : ℕ) :
    (∫ x, r x * cutoff c n (tr μ hb hσ U x) ∂ν₀) ≤ 0 := by
  obtain ⟨a,ha,ht⟩ := recovery ho hb U
  obtain ⟨C,hC,hd⟩ := cutoff_deriv c n
  have h₁ : Tendsto (fun k => ∫ x, r x * cutoff c n (foot (a k).val x) ∂ν₀) atTop
      (𝓝 (∫ x, r x * cutoff c n (tr μ hb hσ U x) ∂ν₀)) := by
    have hc' := (cutoff_smooth c n).continuous
    refine tendsto_integral_of_dominated_convergence (fun x => ‖r x‖)
      (fun k => hu.finite.aestronglyMeasurable.mul (hc'.comp_aestronglyMeasurable
        (show Core Ω (a k).val from (a k).property).foot_cont.aestronglyMeasurable))
      hu.finite.norm (fun k => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (SignTest.unit n _)
    · filter_upwards [ht] with x hx
      exact tendsto_const_nhds.mul ((hc'.tendsto _).comp hx)
  have h₂ := (((tendsto_const_nhds (x := U)).sub ha).norm.mul (ha.norm.const_mul C)).const_mul h
  rw [sub_self,norm_zero,zero_mul,mul_zero] at h₂
  exact le_of_tendsto_of_tendsto h₁ h₂
    (Eventually.of_forall fun k => hu.approx hh (a k) hc n hC hd)

theorem Balance.positive (hu : Balance h U (f-g)) (hh : 0 < h)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : 0 ≤ c)
    (hf : Integrable f ν₀) (hg : Integrable g ν₀)
    (horder : ∀ᵐ x ∂ν₀, 0 < tr μ hb hσ U x - c ↔ 0 < f x) :
    plus ν₀ f ≤ plus ν₀ g := by
  let w := fun x => tr μ hb hσ U x - c
  have hw : AEStronglyMeasurable w ν₀ :=
    (Lp.stronglyMeasurable _).aestronglyMeasurable.sub aestronglyMeasurable_const
  apply le_of_tendsto (SignTest.convergence hf hw horder)
  filter_upwards with n
  have hi (z : E → ℝ) (hz : Integrable z ν₀) :
      Integrable (fun x => z x * cutoff c n (tr μ hb hσ U x)) ν₀ :=
    hz.mul_bdd ((SignTest.continuous n).comp_aestronglyMeasurable hw)
      (Eventually.of_forall fun _ => SignTest.unit n _)
  have he := hu.sign hh ho hb hc n
  simp only [Pi.sub_apply,sub_mul,integral_sub (hi f hf) (hi g hg)] at he
  exact (sub_nonpos.mp he).trans (forcing hg hw n)

end NonLocalLib.Application.E6Cylinder
