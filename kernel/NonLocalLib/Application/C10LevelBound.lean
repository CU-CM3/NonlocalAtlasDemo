module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10LineMass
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

open Compact NonLocalLib.Kernel.Increment

variable {E : Set (Space n)} {R c b : ℝ}

theorem patchLoss (hE : MeasurableSet E) (hf : volume E ≠ ⊤)
    (hD : sectionMass (charField E) ≠ ⊤) :
    volume.real E * (volume.real (ball (0:Space n) R) - volume.real E) ≤
      volume.real (ball (0:Space n) R) * (R * (sectionMass (charField E)).toReal) := by
  let B := ball (0:Space n) R
  let f := charField E
  let F := fun x z => 1 - f (x+z)
  let μ := volume.restrict E
  let ν := volume.restrict B
  have hμ : IsFiniteMeasure μ := ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  have hν : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : Integrable f :=
    (integrable_indicator_iff hE).mpr (integrableOn_const hf)
  have hm : Measurable f := measurable_const.indicator hE
  have hn (x : Space n) : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) x
  have hB (x : Space n) : f x ≤ 1 := by by_cases h : x ∈ E <;> simp [f,charField,h]
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_const (μ:=μ.prod ν) (1:ℝ)).mono'
      (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry F; fun_prop)
    filter_upwards with p
    change ‖1 - f (p.1+p.2)‖ ≤ 1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hB _))]
    exact sub_le_self _ (hn _)
  have hlow (x : Space n) : volume.real B - volume.real E ≤ ∫ z, F x z ∂ν := by
    have h' := hi.comp_add_left x
    have he : (∫ z, f (x+z)) = volume.real E := by
      rw [integral_add_left_eq_self]
      unfold f charField
      rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
    unfold F
    rw [integral_sub (integrable_const (μ:=ν) 1) h'.integrableOn]
    unfold ν
    rw [setIntegral_const,smul_eq_mul,mul_one]
    exact sub_le_sub_left ((setIntegral_le_integral h' (ae_of_all _ fun z => hn _)).trans_eq he) _
  have hhigh : ∀ᵐ z ∂ν, (∫ x, F x z ∂μ) ≤ R * (sectionMass (charField E)).toReal := by
    filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_ball)] with z hz
    have hl : ∀ᵐ x ∂μ, F x z ≤ ‖diff f z x‖ := by
      filter_upwards [ae_restrict_mem hE] with x hx
      have he : f x = 1 := indicator_of_mem hx _
      simp only [F,diff,he,Real.norm_eq_abs]
      exact (neg_sub (f (x+z)) 1).symm.trans_le (neg_le_abs _)
    have hh : Integrable (fun x => F x z) μ :=
      (integrable_const (μ:=μ) (1:ℝ)).sub (hi.comp_add_right z).integrableOn
    refine (integral_mono_ae hh (integrable_diff hi z).norm.integrableOn hl).trans ?_
    refine (setIntegral_le_integral (integrable_diff hi z).norm
      (ae_of_all _ (fun _ => norm_nonneg _))).trans ?_
    exact (fullCost hi hD z).trans (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le
      ENNReal.toReal_nonneg)
  have h₁ := integral_mono (integrable_const (μ:=μ) (volume.real B - volume.real E))
    hF.integral_prod_left hlow
  have h₂ := integral_mono_ae hF.integral_prod_right (integrable_const _) hhigh
  rw [integral_const,measureReal_restrict_apply_univ] at h₁
  rw [integral_const,measureReal_restrict_apply_univ] at h₂
  exact h₁.trans ((integral_integral_swap hF).trans_le h₂)


theorem patchRadius [NeZero n] (hE : MeasurableSet E) (hf : volume E ≠ ⊤)
    (hD : sectionMass (charField E) ≠ ⊤) (he : 0 < volume.real E) :
    ∃ R : ℝ, 0 < R ∧ 2 * volume.real E ≤ 4 * (sectionMass (charField E)).toReal * R ∧
      R^((n:ℝ)-1) ≤ 4 / omega n * (sectionMass (charField E)).toReal := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hω := omegaPos n
  let R := (2 / omega n * volume.real E)^((n:ℝ)⁻¹)
  have hr : 0 < R := by unfold R; positivity
  have hR : volume.real (ball (0:Space n) R) = 2 * volume.real E := by
    rw [Measure.real_def,volume.addHaar_ball_of_pos _ hr,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),
      show Module.finrank ℝ (Space n) = n by simp [Space],← Real.rpow_natCast]
    change ((2 / omega n * volume.real E)^((n:ℝ)⁻¹))^(n:ℝ) * omega n = _
    rw [Real.rpow_inv_rpow (by positivity) hn.ne']
    field_simp
  have hl := patchLoss (R:=R) hE hf hD
  rw [hR,two_mul,add_sub_cancel_right,← two_mul,mul_comm 2 (volume.real E),mul_assoc] at hl
  have h := (mul_le_mul_iff_right₀ he).mp hl
  refine ⟨R,hr,by linarith,?_⟩
  rw [ballVolume _ hr,← Real.rpow_natCast] at hR
  change R^(n:ℝ) * omega n = _ at hR
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  linarith

#print axioms patchRadius
def cutWeight (n : ℕ) [NeZero n] (s b R r : ℝ) :=
  (if r ≤ R then (1:ℝ) * r^s else R^s) * r^(-(n:ℝ)-b)


theorem cutWeightIntegral [NeZero n] (hb : 0 < b) (hbs : b < s) (hR : 0 < R) :
    Integrable (fun x : Space n => cutWeight n s b R ‖x‖) ∧
    (∫ x : Space n, cutWeight n s b R ‖x‖) =
      area n * ((1:ℝ) * R^(s-b)/(s-b) + R^s * R^(-b)/b) := by
  let Q := fun r : ℝ => r^(n-1) • cutWeight n s b R r
  have h₁ : EqOn Q (fun r => (1:ℝ) * r^(s-b-1)) (Ioc (0:ℝ) R) := by
    intro r hr
    simp only [Q,cutWeight,ite_eq_left hr.2,smul_eq_mul,← Real.rpow_natCast,
      Nat.cast_sub (NeZero.one_le : 1 ≤ n),Nat.cast_one]
    rw [mul_assoc ((1:ℝ)),mul_left_comm,← Real.rpow_add hr.1,← Real.rpow_add hr.1]
    ring_nf
  have h₂ : EqOn Q (fun r => R^s * r^(-b-1)) (Ioi R) := by
    intro r hr
    have hr' := hR.trans (mem_Ioi.mp hr)
    simp only [Q,cutWeight,ite_eq_right (not_le.mpr (mem_Ioi.mp hr)),smul_eq_mul,
      ← Real.rpow_natCast,Nat.cast_sub (NeZero.one_le : 1 ≤ n),Nat.cast_one]
    rw [mul_left_comm,← Real.rpow_add hr']
    ring_nf
  have hi₁ : IntegrableOn Q (Ioc 0 R) :=
    IntegrableOn.congr_fun (((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=R)
      (show -1 < s-b-1 by linarith)).1.integrable.const_mul ((1:ℝ))))
        h₁.symm measurableSet_Ioc
  have hi₂ : IntegrableOn Q (Ioi R) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (show -b-1 < -1 by linarith) hR).integrable.const_mul (R^s))
      h₂.symm measurableSet_Ioi
  rw [integrable_fun_norm_addHaar volume (f:=cutWeight n s b R),
    integral_fun_norm_addHaar volume (cutWeight n s b R)]
  simp only [Space,finrank_euclideanSpace_fin]
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  refine ⟨hi₁.union hi₂,?_⟩
  change n • volume.real (ball (0:Space n) 1) • (∫ r in Ioc 0 R ∪ Ioi R, Q r) = _
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁ hi₂,
    setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioi h₂,
    integral_const_mul,integral_const_mul,← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith)),integral_Ioi_rpow_of_lt (by linarith) hR]
  rw [sub_add_cancel,sub_add_cancel,Real.zero_rpow (sub_pos.mpr hbs).ne',
    smul_eq_mul,nsmul_eq_mul]
  unfold area
  ring


def layerConstant (n : ℕ) (c b : ℝ) :=
  (4:ℝ)^c * area n * (1/(c-b)+1/b) * (4 / omega n)^(1-c)

theorem layerConstantPos [NeZero n] (hb : 0 < b) (hbc : b < c) :
    0 < layerConstant n c b := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hω := omegaPos n
  have ha : 0 < area n := mul_pos hn hω
  have := sub_pos.mpr hbc
  unfold layerConstant
  positivity

theorem layerCancel [NeZero n] (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (he : c-b = ((n:ℝ)-1)*(1-c)) {P : ℝ} (hp : 0 < P)
    (hr : 0 < R) (hR : R^((n:ℝ)-1) ≤ 4 / omega n * P) :
    (4*P)^c * (area n * (1 * R^(c-b)/(c-b) + R^c * R^(-b)/b)) ≤
      layerConstant n c b * P := by
  have hω := omegaPos n
  have ha : 0 ≤ area n := by unfold area; positivity
  have hd := sub_pos.mpr hbc
  have ht : R^(c-b) ≤ (4 / omega n)^(1-c) * P^(1-c) := by
    rw [he,Real.rpow_mul hr.le,← Real.mul_rpow (by positivity) hp.le]
    exact Real.rpow_le_rpow (by positivity) hR (by linarith)
  rw [← Real.rpow_add hr,← sub_eq_add_neg,Real.mul_rpow (by positivity) hp.le]
  calc
    _ = 4^c * area n * (1/(c-b)+1/b) * (R^(c-b) * P^c) := by ring
    _ ≤ 4^c * area n * (1/(c-b)+1/b) * ((4/omega n)^(1-c) * P^(1-c) * P^c) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_assoc _ (P^(1-c)),← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
      unfold layerConstant
      ring

/-- Endpoint estimate on a single finite-volume level. The critical
balance c-b = (n-1)(1-c) is used only in layerCancel. -/
theorem patchContent [NeZero n] (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (he : c-b = ((n:ℝ)-1)*(1-c)) (hE : MeasurableSet E) (hf : volume E ≠ ⊤)
    (hD : sectionMass (charField E) ≠ ⊤) :
    (∫⁻ z, ENNReal.ofReal ((cost (charField E) z)^c * weight b z)) ≤
      ENNReal.ofReal (layerConstant n c b) * sectionMass (charField E) := by
  let P := (sectionMass (charField E)).toReal
  have hi : Integrable (charField E) :=
    (integrable_indicator_iff hE).mpr (integrableOn_const hf)
  have hc₁ := hb.trans hbc
  have hV : (∫ x, ‖charField E x‖) = volume.real E := by
    simp [charField,norm_indicator_eq_indicator_norm,integral_indicator hE]
  have hl (z : Space n) : 0 ≤ cost (charField E) z := integral_nonneg fun _ => norm_nonneg _
  have hu (z : Space n) : cost (charField E) z ≤ 2 * volume.real E := by
    rw [← hV]
    exact diff_bound hi z
  rcases lt_or_eq_of_le (show 0 ≤ volume.real E from ENNReal.toReal_nonneg) with hv|hv
  · obtain ⟨R,hR,h₁,h₂⟩ := patchRadius hE hf hD hv
    have hp : 0 < P := by
      by_contra! h
      have h' : 4 * P * R ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) hR.le
      exact (mul_pos (by norm_num : 0 < (2:ℝ)) hv).not_ge (h₁.trans h')
    obtain ⟨hit,het⟩ := cutWeightIntegral (n:=n) hb hbc hR
    let F := fun z : Space n => (4 * P)^c * cutWeight n c b R ‖z‖
    have hF (z) : 0 ≤ F z := by unfold F cutWeight; split <;> positivity
    have h (z) : (cost (charField E) z)^c * weight b z ≤ F z := by
      unfold F cutWeight weight
      rw [show Module.finrank ℝ (Space n) = n by simp [Space],← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      split
      · rw [one_mul,← Real.mul_rpow (by positivity) (norm_nonneg _)]
        apply Real.rpow_le_rpow (hl z) _ hc₁.le
        refine (fullCost hi hD z).trans ?_
        rw [mul_comm ‖z‖]
        exact mul_le_mul_of_nonneg_right (by unfold P; linarith [show 0 ≤ P from hp.le])
          (norm_nonneg _)
      rw [← Real.mul_rpow (by positivity) hR.le]
      exact Real.rpow_le_rpow (hl z) ((hu z).trans h₁) hc₁.le
    refine (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (h z))).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hit.const_mul _) (ae_of_all _ hF),
      integral_const_mul,het,← ENNReal.ofReal_toReal hD,
      ← ENNReal.ofReal_mul (layerConstantPos hb hbc).le]
    exact ENNReal.ofReal_le_ofReal (layerCancel hb hbc hc he hp hR h₂)
  have hz (z) : cost (charField E) z = 0 := le_antisymm ((hu z).trans (by rw [← hv]; simp)) (hl z)
  simp [hz,Real.zero_rpow hc₁.ne']

#print axioms patchContent

end Inversion

end NonLocalLib.Application.C10
