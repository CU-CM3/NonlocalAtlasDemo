module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Angular reduction of truncated half-order integrals

The exclusion radius is strictly positive in all change-of-variables
arguments. Absolute integrability follows from the inverse-square radial
tail. Opposite directions are paired before any singular limit is taken.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set

namespace NonLocalLib.Kernel.Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Polar decomposition for a general real-valued integrand. -/
theorem polar (f : E → ℝ) (hf : Integrable f μ) :
    (∫ h, f h ∂μ) = ∫ ω : sphere (0 : E) 1,
      ∫ t in Ioi (0 : ℝ), t ^ (finrank ℝ E - 1) * f (t • ω.val) ∂volume ∂μ.toSphere := by
  let p := homeomorphUnitSphereProd E
  let g := fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (p.symm z).val
  have change := μ.measurePreserving_homeomorphUnitSphereProd
  have integrable : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) := by
    rw [← change.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have hi : IntegrableOn f ({0}ᶜ : Set E) μ := hf.integrableOn
    rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl] at hi
    simpa only [g, p, Function.comp_def, Homeomorph.symm_apply_apply] using hi
  calc
    _ = ∫ h : ({0}ᶜ : Set E), g (p h) ∂μ.comap (↑) := by
      simp only [g, Homeomorph.symm_apply_apply]
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ z, g z ∂μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1)) :=
      change.integral_comp (Homeomorph.measurableEmbedding _) g
    _ = _ := by
      rw [integral_prod g integrable]
      apply integral_congr_ae
      refine Eventually.of_forall fun ω => ?_
      simp only [g, p, homeomorphUnitSphereProd_symm_apply_coe,
        Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi
          (fun t : ℝ => Real.toNNReal (t ^ (finrank ℝ E - 1)) • f (t • ω.val))]
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp ht).le _),
          smul_eq_mul]
      · exact (measurable_subtypeVal.pow_const _).real_toNNReal

section Cutoff

variable {ε : ℝ}

/-- The numerator divided by the half-order kernel denominator, with the
closed ball of radius ε removed. -/
def cut (v : E → ℝ) (ε : ℝ) (h : E) : ℝ :=
  if ε < ‖h‖ then v h / ‖h‖ ^ (finrank ℝ E + 1) else 0

theorem cancel {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (a : ℝ) :
    t ^ (n - 1) * (a / t ^ (n + 1)) = a / t ^ 2 := by
  have eq : n + 1 = n - 1 + 2 := by omega
  rw [eq, pow_add]
  field_simp

/-- An integrable radial majorant on the complement of the exclusion ball. -/
theorem integrable_cut (hε : 0 < ε) {v : E → ℝ}
    (hv : Measurable v) {M : ℝ} (bounded : ∀ h, |v h| ≤ M) :
    Integrable (cut v ε) μ := by
  let w := fun t : ℝ => if ε < t then M / t ^ (finrank ℝ E + 1) else 0
  have major : Integrable (fun h : E => w ‖h‖) μ := by
    rw [integrable_fun_norm_addHaar μ (f := w)]
    have hi : Integrable ((Ioi ε).indicator (fun t : ℝ => M * t ^ (-2 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hε).const_mul M)
    refine hi.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    by_cases large : ε < t
    · have pos := mem_Ioi.mp ht
      rw [indicator_of_mem (mem_Ioi.mpr large), smul_eq_mul, Real.rpow_neg pos.le, Real.rpow_two]
      unfold w
      rw [ite_eq_left large, cancel pos finrank_pos, div_eq_mul_inv]
    · simp only [w, ite_eq_right large, indicator_of_notMem (show t ∉ Ioi ε from large), smul_zero]
  apply major.mono'
  · exact (Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      (hv.div (measurable_norm.pow_const _)) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun h => ?_
    unfold cut w
    split
    · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg h) _)]
      exact div_le_div_of_nonneg_right (bounded h) (pow_nonneg (norm_nonneg h) _)
    · exact (norm_zero : ‖(0 : ℝ)‖ = 0).le

/-- Radial cancellation of the power n+1 against the Jacobian. -/
theorem integral_cut (hε : 0 < ε) (v : E → ℝ) (hi : Integrable (cut v ε) μ) :
    (∫ h, cut v ε h ∂μ) = ∫ ω : sphere (0 : E) 1,
      ∫ t in Ioi ε, v (t • ω.val) / t ^ 2 ∂volume ∂μ.toSphere := by
  rw [polar μ _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  have sub : Ioi ε ∩ Ioi 0 = Ioi ε := inter_eq_left.mpr (Ioi_subset_Ioi hε.le)
  dsimp only
  conv_rhs => rw [← integral_indicator measurableSet_Ioi]
  have aux :
      (∫ t in Ioi (0 : ℝ), (Ioi ε).indicator (fun z => v (z • ω.val) / z ^ 2) t) =
      ∫ t, (Ioi ε).indicator (fun z => v (z • ω.val) / z ^ 2) t := by
    rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, sub]
  rw [← aux]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have pos := mem_Ioi.mp ht
  have norm : ‖t • ω.val‖ = t := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp ω.property, mul_one, Real.norm_of_nonneg pos.le]
  dsimp only
  rw [cut, norm]
  by_cases large : ε < t
  · rw [ite_eq_left large, indicator_of_mem (mem_Ioi.mpr large), cancel pos finrank_pos]
  · rw [ite_eq_right large, indicator_of_notMem (show t ∉ Ioi ε from large), mul_zero]

/-- Symmetrization occurs at a fixed cutoff. The two half-rays need not
have limits separately when the excluded ball shrinks. -/
theorem opposite (hε : 0 < ε) {v : E → ℝ}
    (hv : Measurable v) {M : ℝ} (bounded : ∀ h, |v h| ≤ M) :
    2 * (∫ h, cut v ε h ∂μ) = ∫ ω : sphere (0 : E) 1,
      ∫ t in Ioi ε, (v (t • ω.val) + v (-(t • ω.val))) / t ^ 2 ∂volume ∂μ.toSphere := by
  let u := fun h => v h + v (-h)
  have hi := integrable_cut μ hε hv bounded
  have hn : Integrable (cut (fun z => v (-z)) ε) μ := integrable_cut μ hε (hv.comp measurable_neg) (fun h => bounded (-h))
  have eq : cut u ε = fun h => cut v ε h + cut (fun z => v (-z)) ε h := by
    ext h
    unfold cut u
    split <;> simp [add_div]
  have neg : cut (fun z => v (-z)) ε = fun h => cut v ε (-h) := by
    ext h
    simp [cut]
  have hu : Integrable (cut u ε) μ := by
    rw [eq]
    exact hi.add hn
  rw [← integral_cut μ hε u hu, eq]
  dsimp only
  rw [integral_add hi hn, neg]
  dsimp only
  rw [integral_neg_eq_self, two_mul]

end Cutoff

end NonLocalLib.Kernel.Angular
