module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10PotentialKernel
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

open Derivative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (Space n)} [SigmaFinite μ]
    {ψ : Space n → ℝ} {g : Space n → E}

/-- Mixed Riesz integral in base/increment coordinates. The near part
uses local kernel integrability and a uniform test bound. The far part
uses only the L¹ norms of the test and the source. -/
def mixed (s : ℝ) (ψ : Space n → ℝ) (g : Space n → E) (x z : Space n) :=
  (riesz s z * ψ (x+z)) • g x

theorem mixedInt [NeZero n] (hs : 0 < s) (hs' : s < 1) (hg : Integrable g μ)
    (hm : Measurable ψ) (hi : Integrable ψ) {B : ℝ} (hb : ∀ y, ‖ψ y‖ ≤ B) :
    Integrable (Function.uncurry (mixed s ψ g)) (μ.prod volume) := by
  have h₁ := (hg.norm.mul_prod (smallInt (n:=n) hs')).mul_const B
  have h₂ := (measurePreserving_prod_add μ volume).integrable_comp_of_integrable
    (hg.norm.mul_prod hi.norm)
  have h₃ : Measurable (fun p : Space n × Space n => riesz s p.2 * ψ (p.1+p.2)) := by
    unfold riesz
    fun_prop
  apply (h₁.add h₂).mono' (h₃.aestronglyMeasurable.smul hg.1.comp_fst)
  filter_upwards with p
  obtain ⟨x,z⟩ := p
  change ‖(riesz s z * ψ (x+z)) • g x‖ ≤
    ‖g x‖ * smallPart s n z * B + ‖g x‖ * ‖ψ (x+z)‖
  rw [norm_smul,norm_mul,Real.norm_of_nonneg (rieszPos _ _),mul_comm _ ‖g x‖,
    mul_assoc ‖g x‖,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (smallBound hs z) (norm_nonneg _)).trans ?_
  rw [add_mul,one_mul]
  have hp : 0 ≤ smallPart s n z := indicator_nonneg (fun _ _ => rieszPos _ _) _
  exact add_le_add (mul_le_mul_of_nonneg_left (hb _) hp) le_rfl

def measurePotential (s : ℝ) (μ : Measure (Space n)) (g : Space n → E) (y : Space n) :=
  ∫ x, riesz s (y-x) • g x ∂μ

def weighted (s : ℝ) (ψ : Space n → ℝ) (g : Space n → E) (x y : Space n) :=
  ψ y • riesz s (y-x) • g x

theorem weightedInt [NeZero n] (hs : 0 < s) (hs' : s < 1) (hg : Integrable g μ)
    (hm : Measurable ψ) (hi : Integrable ψ) {B : ℝ} (hb : ∀ y, ‖ψ y‖ ≤ B) :
    Integrable (Function.uncurry (weighted s ψ g)) (μ.prod volume) := by
  apply ((measurePreserving_prod_sub μ volume).integrable_comp_of_integrable
    (mixedInt hs hs' hg hm hi hb)).congr
  filter_upwards with p
  simp [Function.uncurry,mixed,weighted,smul_smul,mul_comm]

theorem potentialTests [NeZero n] (hs : 0 < s) (hs' : s < 1) (hg : Integrable g μ)
    (hm : Measurable ψ) (hi : Integrable ψ) {B : ℝ} (hb : ∀ y, ‖ψ y‖ ≤ B) :
    Integrable (fun y => ψ y • measurePotential s μ g y) ∧
    (∫ y, ψ y • measurePotential s μ g y) =
      ∫ z, ∫ x, mixed s ψ g x z ∂μ := by
  have hw := weightedInt hs hs' hg hm hi hb
  have he (y) : ψ y • measurePotential s μ g y = ∫ x, weighted s ψ g x y ∂μ := by
    rw [measurePotential,← integral_smul]
    rfl
  simp only [he]
  refine ⟨hw.integral_prod_right,?_⟩
  rw [← integral_integral_swap hw,← integral_integral_swap (mixedInt hs hs' hg hm hi hb)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_add_left_eq_self (weighted s ψ g x) x]
  simp [weighted,mixed,smul_smul,mul_comm]

theorem potentialLocal [NeZero n] (hs : 0 < s) (hs' : s < 1) (hg : Integrable g μ) :
    LocallyIntegrable (measurePotential s μ g) volume ∧
    ∀ᵐ y, Integrable (fun x => riesz s (y-x) • g x) μ := by
  have h (K : Set (Space n)) (hk : IsCompact K) :
      IntegrableOn (measurePotential s μ g) K ∧
      ∀ᵐ y, y ∈ K → Integrable (fun x => riesz s (y-x) • g x) μ := by
    have h₁ : Measurable (charField K) := measurable_const.indicator hk.measurableSet
    have h₂ : Integrable (charField K) :=
      (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
    have h₃ (y) : ‖charField K y‖ ≤ 1 := by
      by_cases hy : y ∈ K <;> simp [charField,hy]
    constructor
    · rw [← integrable_indicator_iff hk.measurableSet]
      apply (potentialTests hs hs' hg h₁ h₂ h₃).1.congr
      filter_upwards with y
      by_cases hy : y ∈ K <;> simp [charField,hy]
    filter_upwards [(weightedInt hs hs' hg h₁ h₂ h₃).prod_left_ae] with y hy
    intro hK
    simpa [Function.uncurry,weighted,charField,hK] using hy
  refine ⟨locallyIntegrable_iff.mpr fun K hK => (h K hK).1,?_⟩
  have hh := ae_all_iff.mpr (fun k : ℕ =>
    (h (closedBall 0 (k:ℝ)) (isCompact_closedBall _ _)).2)
  filter_upwards [hh] with y hy
  obtain ⟨k,hk⟩ := exists_nat_gt (dist y 0)
  exact hy k (mem_closedBall.mpr hk.le)

#print axioms potentialLocal

variable {f : Space n → ℝ} {σ : Space n → Space n} {D : VectorMeasure (Space n) (Space n)}

theorem classicalTwist (hD : ClassicalPolar f D σ)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space n) (z : Space n)
    (hσ : Integrable (fun x => mixed s ψ σ x z) D.variation) :
    (∫ x, mixed s (ordinary ψ v) f x z) =
      -⟪v, ∫ x, mixed s ψ σ x z ∂D.variation⟫ := by
  have hd' : ContDiff ℝ ∞ (fun x => ψ (x+z)) := hd.comp (contDiff_id.add contDiff_const)
  have hc' : HasCompactSupport (fun x => ψ (x+z)) := hc.comp_homeomorph (Homeomorph.addRight z)
  have hh := hD.2.2.2.2 _ hd' hc' v
  simp only [ordinaryShift hd] at hh
  rw [← integral_inner hσ]
  simp only [mixed,real_inner_smul_right,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [show (fun x => ordinary ψ v (x+z) * f x) =
    (fun x => f x * ordinary ψ v (x+z)) from funext (fun x => mul_comm _ _),hh,mul_neg]

theorem testPotential [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hD : ClassicalPolar f D σ)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space n) :
    (∫ x, f x * div s (fun y => ψ y • v) x) =
      -(factor n s * ⟪v, ∫ x, ψ x • measurePotential s D.variation σ x⟫) := by
  let _ := hD.1
  have hrow := (smoothGradient hs hs' hd hc).2.1
  have he (x) : div s (fun y => ψ y • v) x = ⟪v,grad s ψ x⟫ := by
    change _ = ⟪v, ∫ z, increment s ψ x z⟫
    rw [← integral_inner (hrow x)]
    simp only [div,divergence,trace,← sub_smul,real_inner_smul_left,
      increment,NonLocalLib.Kernel.Translation.slope,real_inner_smul_right]
  have hF (x) : f x * div s (fun y => ψ y • v) x =
      factor n s * ∫ z, mixed s (ordinary ψ v) f x z := by
    rw [he,potentialSmooth hs hs' hd hc]
    simp only [mixed,smul_eq_mul,integral_mul_const]
    ring
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hd.continuous
  have hi : Integrable ψ := hd.continuous.integrable_of_hasCompactSupport hc
  have hm := mixedInt hs hs' hD.2.1 hd.continuous.measurable hi hB
  obtain ⟨hd',hc'⟩ := ordinarySmooth hd hc v
  obtain ⟨B',hB'⟩ := hc'.exists_bound_of_continuous hd'.continuous
  have hi' : Integrable (ordinary ψ v) := hd'.continuous.integrable_of_hasCompactSupport hc'
  have hm' := mixedInt hs hs' hf hd'.continuous.measurable hi' hB'
  have hmi : Integrable (fun z => ∫ x, mixed s ψ σ x z ∂D.variation) := hm.integral_prod_right
  simp only [hF,integral_const_mul]
  rw [integral_integral_swap hm',
    (potentialTests hs hs' hD.2.1 hd.continuous.measurable hi hB).2,
    ← integral_inner hmi,← mul_neg,← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [hm.prod_left_ae] with z hz
  exact classicalTwist hD hd hc v z hz

#print axioms testPotential

theorem gradientPotential [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hD : ClassicalPolar f D σ)
    {G : Space n → Space n} (hg : represents s f volume G) :
    G =ᵐ[volume] (fun y => factor n s • measurePotential s D.variation σ y) := by
  let _ := hD.1
  have hL := (potentialLocal hs hs' hD.2.1).1
  apply ae_eq_of_integral_contDiff_smul_eq hg.1.locallyIntegrable
    (hL.smul (factor n s))
  intro u hd hc
  apply ext_inner_left ℝ
  intro v
  have hi := hg.1.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hd.continuous hc
  have hh := neg_injective ((hg.2 (fun y => u y • v) (hd.smul contDiff_const)
    hc.smul_right).symm.trans (testPotential hs hs' hf hD hd hc v))
  rw [← integral_inner hi]
  have he (x) : u x • factor n s • measurePotential s D.variation σ x =
      factor n s • u x • measurePotential s D.variation σ x := smul_comm _ _ _
  simp only [real_inner_smul_left] at hh
  simpa only [Pi.smul_apply,he,integral_smul,real_inner_smul_right] using hh

#print axioms gradientPotential

end Inversion

end NonLocalLib.Application.C10
