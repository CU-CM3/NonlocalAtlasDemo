module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10PerimeterCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Average NonLocalLib.Application.C10.Inversion NonLocalLib.Kernel.LocalFatou NonLocalLib.Kernel.Increment Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Compact

variable {n : ℕ} {f : Space n → ℝ} {u : ℕ → Space n → ℝ}
  {s M R : ℝ} {A : Set (Space n)}

open NonLocalLib.Application.C10.Derivative NonLocalLib.Application.C10.Lebesgue

variable {E : Set (Space n)} {D : VectorMeasure (Space n) (Space n)}

def omega (n : ℕ) := volume.real (ball (0:Space n) 1)

theorem omegaPos (n : ℕ) : 0 < omega n :=
  ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num : (0:ℝ)<1)).ne'
    measure_ball_lt_top.ne

/-- Averaging translations over a ball forces a volume loss inside
E. This argument uses only the translation estimate, independently of
the endpoint Sobolev inequality. -/
theorem averagedLoss [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hf : volume E ≠ ⊤)
    (hD : Polar s (charField E) D) :
    volume.real E * (volume.real (ball (0:Space n) R) - volume.real E) ≤
      volume.real (ball (0:Space n) R) * (gamma n s * R^s * D.variation.real univ) := by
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
  have hhigh : ∀ᵐ z ∂ν, (∫ x, F x z ∂μ) ≤ gamma n s * R^s * D.variation.real univ := by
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
    exact (translation hs hs' hi hD z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (mem_ball_zero_iff.mp hz).le
        hs.le) (gammaPos hs hs').le) ENNReal.toReal_nonneg)
  have h₁ := integral_mono (integrable_const (μ:=μ) (volume.real B - volume.real E))
    hF.integral_prod_left hlow
  have h₂ := integral_mono_ae hF.integral_prod_right (integrable_const _) hhigh
  rw [integral_const,measureReal_restrict_apply_univ] at h₁
  rw [integral_const,measureReal_restrict_apply_univ] at h₂
  exact h₁.trans ((integral_integral_swap hF).trans_le h₂)

#print axioms averagedLoss

def isoConstant (n : ℕ) [NeZero n] (s : ℝ) :=
  2 * gamma n s * (2 / omega n)^(s/(n:ℝ))

theorem inequality [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hf : volume E ≠ ⊤)
    (hD : Polar s (charField E) D) :
    (volume.real E)^(((n:ℝ)-s)/n) ≤ isoConstant n s * D.variation.real univ := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have hω := omegaPos n
  have hγ := gammaPos (n:=n) hs hs'
  have hp : 0 < ((n:ℝ)-s)/n := div_pos (by linarith) hn
  have hc : 0 < isoConstant n s := by unfold isoConstant; positivity
  rcases lt_or_eq_of_le (show 0 ≤ volume.real E from ENNReal.toReal_nonneg) with he|he
  · let R := (2 / omega n * volume.real E)^((n:ℝ)⁻¹)
    have hr : 0 < R := by unfold R; positivity
    have hR : volume.real (ball (0:Space n) R) = 2 * volume.real E := by
      rw [Measure.real_def,volume.addHaar_ball_of_pos _ hr,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),
        show Module.finrank ℝ (Space n) = n by simp [Space],← Real.rpow_natCast]
      change ((2 / omega n * volume.real E)^((n:ℝ)⁻¹))^(n:ℝ) * omega n = _
      rw [Real.rpow_inv_rpow (by positivity) hn.ne']
      field_simp
    have hl := averagedLoss (R:=R) hs hs' hE hf hD
    rw [hR,two_mul,add_sub_cancel_right,← two_mul,mul_comm 2 (volume.real E),mul_assoc] at hl
    have h := (mul_le_mul_iff_right₀ he).mp hl
    have h' : R^s = (2 / omega n)^(s/(n:ℝ)) * (volume.real E)^(s/(n:ℝ)) := by
      unfold R
      rw [← Real.rpow_mul (by positivity),show (n:ℝ)⁻¹*s=s/n by ring,
        Real.mul_rpow (by positivity) he.le]
    rw [h'] at h
    rw [sub_div,div_self hn.ne',Real.rpow_sub he,Real.rpow_one,
      div_le_iff₀ (Real.rpow_pos_of_pos he _)]
    unfold isoConstant
    exact h.trans_eq (by ring)
  · rw [← he,Real.zero_rpow hp.ne']
    exact mul_nonneg hc.le ENNReal.toReal_nonneg

-- claim: C10-t4-4@1
/-- Theorem 4.4, p. 32, (4.5). For n ≥ 2 (indeed n ≥ 1) choose
one constant depending only on dimension and order. Lebesgue
measurability, finite volume and bounded perimeter tests are enough.
The proof averages translations over a ball of twice the given
volume and does not assume the fractional Sobolev theorem. -/
theorem isoperimetric [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Set (Space n), NullMeasurableSet E volume →
      volume E ≠ ⊤ → BddAbove (perimeterTests s E univ) →
      ∃ D, Polar s (charField E) D ∧
        (volume.real E)^(((n:ℝ)-s)/n) ≤ C * D.variation.real univ := by
  have hω := omegaPos n
  have hγ := gammaPos (n:=n) hs hs'
  refine ⟨isoConstant n s,by unfold isoConstant; positivity,?_⟩
  intro E hE hf h
  rw [perimeterValues s hE] at h
  obtain ⟨D,hD,_⟩ := uniqueDerivative hs hs' (charBound hE Subset.rfl hf).1 h
  refine ⟨D,hD,?_⟩
  obtain ⟨B,_,hB,he⟩ := hE.exists_measurable_superset_ae_eq
  have hD' : Polar s (charField B) D := by
    simpa only [Polar,represents,classAction he] using hD
  have he' : volume.real B = volume.real E := congrArg ENNReal.toReal (measure_congr he)
  rw [← he']
  exact inequality hs hs' hB ((measure_congr he).trans_ne hf) hD'

#print axioms isoperimetric

end Compact

end NonLocalLib.Application.C10
